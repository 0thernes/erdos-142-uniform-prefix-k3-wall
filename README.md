# Universal $k = 3$ Uniform Prefix $1/4$ Pure-Gap Wall & Pythagorean-Comma Obstruction

- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Toolchain:** Zero-Mathlib Lean `v4.35.0` (zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice` — strictly `[propext, Quot.sound]` or 0 axioms)

## Overview

Companion to `erdos-142-atlas` Issue #8 and `lab/uniform_prefix_k4/` (which broke `1/4 → 1/3` for all $k \ge 4$), this package proves seven sharp constructive structural theorems on infinite 3-AP-free prefix constructions:

1. **Telescoping Half-Horizon Bound (`pure_gap_cumulative_bound`):** For every crossing-free pure-gap schedule `(M_j, G_j)` (`2 M_i ≤ G_i`, `M_{i+1} + M_i ≤ 2 G_i`, `G_i ≤ M_{i+1}`), $2 \sum_{i < j} (M_{i+1} - G_i) + M_0 \le M_j$.
2. **Universal $1/4$ Pure-Gap Wall (`pure_gap_quarter_wall`, `pure_gap_quarter_ratio`):** $4 \sum_{i < j} (M_{i+1} - G_i) + 2 M_0 \le G_j$ at every gap end $G_j$.
3. **Exact Base-3 Tightness (`base3Schedule_tight`):** Equality $4 \sum_{i < j} (3^{i+1} - 2 \cdot 3^i) + 2 = 2 \cdot 3^j$ holds at every stage $j$.
4. **Mod-3 Parallel Universe Independence (`mod3_zero_one_no_mixed_ap3`):** Any 3-AP-free $A \subseteq 3\mathbb{Z}$ and $B \subseteq 3\mathbb{Z}+1$ have zero mixed 3-APs.
5. **Pythagorean-Comma Ceiling (`parallel_mod3_pythagorean_comma`, 0 axioms):** $3^8 < 3^3 \cdot 2^8 \iff 3^5 = 243 < 256 = 2^8 \iff \frac{2}{3}\log_3(3/2) < 1/4$, certifying that even two optimal phase-shifted base-3 universes on $3\mathbb{Z}$ and $3\mathbb{Z}+1$ stay strictly below $1/4$.
6. **Base-4 Crossing Witness at $k = 3$ (`k3_base4_crossing_witness`):** Explicit witness $\{1, 4, 7\}$ refuting $[0, M) \cup [2M, 4M)$ at $k = 3$.
7. **Zero-Gap Two-Parity Gluing (`parity_two_block_zero_gap`):** Adjacent even/odd blocks on $[0, L)$ and $[L, 2L)$ produce zero crossing 3-APs.

## Reproduction

```bash
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh UniformPrefixK3Wall
lake env leanchecker --fresh Solution
sha256sum -c CHECKSUMS.sha256
```

## Honest Verification Boundaries

AI assistance was used for formalization and proof engineering under human mathematical direction. This work has not undergone external peer review. These theorems establish sharp structural barriers for pure-gap and parallel mod-3 constructions at $k = 3$; the unrestricted $k = 3$ uniform prefix $\liminf > 1/4$ question (allowing non-pure-gap / non-congruence interleaving) and Erdős Problem #142 remain open.
