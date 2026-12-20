# A sharp quarter bound for the length of pure-gap blocks

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Independent researcher · Apache-2.0

**SP-46 · gap · proof-checked.** At each gap end, the available length of the preceding blocks in a `PureGapSchedule` is at most one quarter of the horizon. The base-three schedule attains equality in the bound with its initial correction. This is a statement about *interval lengths*. The initial segment $[0,M_0)$ is excluded from the block sum.

[Lean source](UniformPrefixK3Wall.lean) · [Seven comparison targets](Solution.lean) · [Dependency checks](VerifyAxioms.lean) · [Expected output](axioms.txt) · [Citation](CITATION.cff) · [Metadata](formalization.yaml)

## What the quarter means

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

Use Lean 4.35.0 with Lake. No Mathlib checkout is needed. From this directory run

```sh
sha256sum -c CHECKSUMS.sha256
lake build UniformPrefixK3Wall Solution
lake env lean -DwarningAsError=true VerifyAxioms.lean > actual.txt
diff -u axioms.txt actual.txt
lake env leanchecker --fresh UniformPrefixK3Wall
lake env leanchecker --fresh Solution
```

The dependency file requests eight results from the main development and seven targets from `Solution.lean`. Expect only `propext` and `Quot.sound` or no axioms. [Challenge.lean](Challenge.lean) is an isolated comparison template with seven intentional `sorry` placeholders. It is excluded from the proof targets. The zero-placeholder claim covers the proof modules only. A matching checksum checks file integrity against the manifest. It does not authenticate the author.

The project records AI assistance with formalization and proof engineering. Review is self-assessed. No external peer review is claimed.
