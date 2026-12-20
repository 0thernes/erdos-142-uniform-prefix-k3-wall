"""Replay the separated-block study in a private build directory (Python 3.10+)."""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("UniformPrefixK3Wall", "Solution")
ALLOWED = {"propext", "Quot.sound"}
PREFIX = "UniformPrefixK3Wall.Palomar."
SOURCES = {"UniformPrefixK3Wall.lean", "Solution.lean", "VerifyAxioms.lean",
           "Challenge.lean", "comparator.json", "axioms.txt", "lakefile.toml", "lake-manifest.json",
           "lean-toolchain", "verify.py", "README.md", "formalization.yaml",
           ".github/workflows/verify.yml"}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read_sources():
    contents = {}
    for row in (ROOT / "CHECKSUMS.sha256").read_text("utf8").splitlines():
        digest, name = row.split("  ", 1)
        path = (ROOT / name).resolve()
        require(name not in contents and path.is_relative_to(ROOT), name)
        value = path.read_bytes()
        require(hashlib.sha256(value).hexdigest() == digest, "Changed file: " + name)
        contents[name] = value
    require(SOURCES <= contents.keys(), "Missing inputs in manifest")
    return contents


def check_statements(contents):
    cfg = json.loads(contents["comparator.json"])
    targets = cfg["theorem_names"]
    require(len(set(targets)) == len(targets) == 7, "Expected seven unique targets")
    require(set(cfg["permitted_axioms"]) == ALLOWED, "Changed trust policy")
    require((cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution"),
            "Unexpected comparison modules")
    template = contents["Challenge.lean"].decode()
    solution = contents["Solution.lean"].decode()
    namespace = "namespace UniformPrefixK3Wall.Palomar\n"
    for text in (template, solution):
        require(text.count(namespace) == 1, "Unexpected namespace")
    shared = template.split(namespace)[1].split("\ntheorem target_", 1)[0]
    actual = solution.split(namespace)[1].split("\nprivate def toCore ", 1)[0]
    require(shared.strip() and shared == actual, "Shared definitions differ")
    sigs = re.findall(r"^theorem (target_\w+)(.*?) := by\n  sorry$", template, re.M | re.S)
    require([PREFIX + name for name, _ in sigs] == targets, "Challenge target list")
    for name, sig in sigs:
        require(solution.count("\ntheorem " + name + sig + " :=") == 1,
                "Target header differs from Challenge.lean: " + name)
    # This is a textual guard against accidental drift. The external comparator
    # runs separately. This script makes no external acceptance claim.
    core = ["UniformPrefixK3Wall." + name.removeprefix("target_") for name, _ in sigs]
    expected = set(core + targets + ["UniformPrefixK3Wall.pure_gap_quarter_ratio"])
    audit = contents["VerifyAxioms.lean"].decode()
    reports = re.findall(r"^#print axioms (\S+)$", audit, re.M)
    require(len(reports) == len(expected) and set(reports) == expected, "Missing audit target")
    return expected


def check_reports(text, expected):
    found = set()
    pat = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
    for line in text.splitlines():
        match = pat.fullmatch(line.strip())
        if match is None:
            continue
        name, raw = match.groups()
        require(name in expected and name not in found, "Duplicate or unknown result: " + name)
        dependencies = {a.strip() for a in (raw or "").split(",") if a.strip()}
        require(dependencies <= ALLOWED, "Disallowed axiom for " + name)
        if name.endswith("parallel_mod3_pythagorean_comma"):
            require(not dependencies, "Integer certificate now uses axioms")
        found.add(name)
    require(found == expected, "Missing dependency reports: " + str(sorted(expected - found)))


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    files = read_sources()
    expected = check_statements(files)
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        build = Path(tmp)
        # The statement template is deliberately absent from the proof build.
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "VerifyAxioms.lean", "Solution.lean", "UniformPrefixK3Wall.lean"):
            (build / name).write_bytes(files[name])
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("LEAN_SRC_PATH", None)
        env.setdefault("LEAN_NUM_THREADS", "1")

        def lake(*args):
            process = subprocess.run(["lake", *args], cwd=build, env=env,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     encoding="utf8")
            print(process.stdout, end="", flush=True)
            process.check_returncode()
            return process.stdout

        version = lake("env", "lean", "--version")
        require(re.search(r"version 4\.35\.0[ ,]", version), "Wrong Lean version")
        lake("build", *MODULES)
        reports = lake("env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean")
        check_reports(reports, expected)
        require(reports == files["axioms.txt"].decode(), "Dependency output differs from axioms.txt")
        for module in MODULES:
            lake("env", "leanchecker", "--fresh", module)
    print(f"PASS. {len(files)} file digests, seven target headers, {len(expected)} dependency reports and two kernel replays.")


if __name__ == "__main__":
    main()
