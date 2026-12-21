# Sharp bounds for separated blocks without crossing progressions

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent researcher · Apache-2.0

**SP-46 · gap · proof-checked.** At each gap end, the available length of the preceding blocks in a `PureGapSchedule` is at most one quarter of the horizon. The base-three schedule attains equality in the bound with its initial correction. This is a statement about *interval lengths*. The initial segment $[0,M_0)$ is excluded from the block sum. Erdős #142 remains open.

[Lean source](UniformPrefixK3Wall.lean) · [Seven comparison targets](Solution.lean) · [Dependency checks](VerifyAxioms.lean) · [Expected output](axioms.txt) · [Citation](CITATION.cff) · [Metadata](formalization.yaml)

## Why the two quarter bounds are compatible

The [two-page note](review/BlockLengths.pdf) ([LaTeX](review/BlockLengths.tex)) derives the original length inequality and explains the choice of denominator. Here the fraction is $S_j/G_j$. The [strict-quarter theorem](https://github.com/0thernes/erdos-142-atlas/blob/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter/Audit.lean) compares the count in one infinite progression-free set to the finite maximum $r_3(n)$ at every prefix. Dividing by a smaller denominator can increase a ratio. The length inequality therefore gives no quarter ceiling for that comparison. The note also gives examples using residues, parity and a failed placement.

## The original quarter bound

Write $M_i$ for the old horizon and $G_i$ for the start of the new block $[G_i,M_{i+1})$. The model assumes

$$
2M_i\le G_i,\qquad M_{i+1}+M_i\le2G_i,\qquad G_i\le M_{i+1}.
$$

These are sufficient separation conditions. The definition does not assert they are necessary for a particular choice of points. Put $S_j=\sum_{i<j}(M_{i+1}-G_i)$. The second condition gives $2(M_{i+1}-G_i)\le M_{i+1}-M_i$. Summing and using the first condition gives

$$
2S_j+M_0\le M_j,\qquad 4S_j+2M_0\le G_j.
$$

For $M_j=3^j$ and $G_j=2\cdot3^j$, the second bound is an equality at every stage, including $j=0$. No division by a zero horizon is needed.

**SP-46 · issue · proof-checked.** [Atlas issue 8](https://github.com/0thernes/erdos-142-atlas/issues/8) has an affirmative answer. In the [unrestricted proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/strict_quarter), a single infinite three-term-progression-free set $A$ and a fixed integer $q>0$ satisfy $(q+1)r_3(n)\le4q|A\cap[0,n)|$ for every $n\ge0$. Here $r_3(n)$ is the finite optimum on $[0,n)$. The result above compares $S_j$ with $G_j$. It gives no upper bound of $1/4$ for the ratio with denominator $r_3(G_j)$. The optimal uniform constant and the asymptotic formula in Erdős #142 remain separate questions.

## Exact integer endpoints

[Paper](review/IntegerGap.pdf) · [LaTeX](review/IntegerGap.tex) · [Lean proof](IntegerGap.lean) · [Enumeration](review/enumerate.py)

For $1\le M\le G<N$, every pair of internally progression-free subsets of $[0,M)$ and $[G,N)$ has progression-free union exactly when

$$
2M\le G+1,\qquad N+M\le2G+1.
$$

A crossing produces a counterexample with two points on one side and one on the other. For $M=2,G=3,N=5$ the points $0,1,3,4$ are safe even though both unshifted tests fail.

The sharp bounds depend on the schedule. The exact model requires a positive initial horizon and nonempty new blocks. It permits adjacent intervals. In both models $S_j$ excludes the initial segment.

| Schedule | Bound at the start of block $j$ | Witness |
| --- | --- | --- |
| Original sufficient margins | $4S_j+2M_0\le G_j$ | $M_j=3^j$ and $G_j=2M_j$ |
| Exact endpoints | $4S_j+2M_0\le G_j+1+2j$ | $M_0=2$, $G_i=2M_i-1$, $M_{i+1}=3M_i-1$ |
| Exact endpoints, all stages | $3S_j\le G_j$ | Starting the same recurrence at $M_0=1$ gives $S_1=1$ and $G_1=3$ |

For the second row, $S_2/G_2=7/27>1/4$. At every stage $j\ge4k$ with $k\ge1$, the exact model gives $S_j/G_j\le1/4+1/(4k)$. Thus the largest possible limiting upper ratio is still one quarter. Lean checks the integer inequalities, the sharp examples and their quantifiers. The paper gives the real limit argument.

The independent script checks all 147,440 endpoint triples through $N=96$. It finds 49,920 safe placements, including 1,536 missed by the original test. It also checks all 15,869 pairs of internally safe subsets through $N=10$, all 368,046 finite schedule extensions with endpoint at most 48, and 1,000 stages of the second row.

## What Lean checks

All predicates concern natural numbers. The arithmetic progressions are strictly increasing triples with equal successive differences.

| Declaration in `UniformPrefixK3Wall` | Checked statement |
| --- | --- |
| `pure_gap_cumulative_bound` | The telescoping bound for $S_j$ |
| `pure_gap_quarter_wall`, `pure_gap_quarter_ratio` | The corrected bound and its weaker form $4S_j\le G_j$ |
| `base3Schedule_tight` | Equality for the specified schedule |
| `mod3_zero_one_no_mixed_ap3` | The union of two progression-free sets in residues 0 and 1 modulo 3 is progression-free |
| `parallel_mod3_pythagorean_comma` | $3^8<3^3 2^8$ and the integer comparison $3^5=243<256=2^8$ |
| `k3_base4_crossing_witness` | Two admissible pieces at $M=2$ produce the triple $1,4,7$ after gluing |
| `parity_two_block_zero_gap` | An even progression-free set below $L$ and an odd one at or above $L$ have progression-free union. The upper block has no imposed upper endpoint |

**Derived.** Taking base-three logarithms of $(3/2)^8<3^3$ gives $\frac23\log_3(3/2)<1/4$. The integer comparison alone gives no averaging theorem for arbitrary phase shifts. For a separate two-schedule result see [the finite-window proof](https://github.com/0thernes/erdos-142-atlas/tree/55c7981d9144c6d05a0a051f758d0a3d0f1f859c/lab/two_schedules).

## Reproduce the checks

Use Lean 4.35.0 with Lake and Python 3.10 or newer. Run `python3 -I -B verify.py` to check SHA-256 digests, compare the seven target headers, reject eleven corrupted inputs, enumerate finite cases, build in a clean directory and replay all three proof modules. No Mathlib checkout is needed. For a manual replay from a clean checkout use

```sh
sha256sum -c CHECKSUMS.sha256
python3 -I -B review/enumerate.py
lake build UniformPrefixK3Wall Solution IntegerGap
lake env lean -DwarningAsError=true VerifyAxioms.lean > actual.txt
diff -u axioms.txt actual.txt
lake env leanchecker --fresh UniformPrefixK3Wall
lake env leanchecker --fresh Solution
lake env leanchecker --fresh IntegerGap
```

Rebuild the explanatory note with `tectonic review/BlockLengths.tex` and the exact endpoint paper with `tectonic review/IntegerGap.tex` (tested with Tectonic 0.17.0). PDF timestamps can vary between builds.

The dependency file requests eight results from the main development, seven targets from `Solution.lean` and fourteen results from `IntegerGap.lean`. It separately type-checks the subset theorem against the original progression-free predicate, the rate, the one-third bound and the strict comparison. The seven comparison targets are unchanged. Expect only `propext` and `Quot.sound` or no axioms. [Challenge.lean](Challenge.lean) is an isolated comparison template with seven intentional `sorry` placeholders. It is excluded from the proof targets. The zero-placeholder claim covers the proof modules only. A matching checksum checks file integrity against the manifest. It does not authenticate the author.

The project records AI assistance with formalization and proof engineering. Review is self-assessed. No external peer review is claimed.
