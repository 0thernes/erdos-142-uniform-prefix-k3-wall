module
public import UniformPrefixK3Wall
public import Solution
public import IntegerGap

#print axioms UniformPrefixK3Wall.pure_gap_cumulative_bound
#print axioms UniformPrefixK3Wall.pure_gap_quarter_wall
#print axioms UniformPrefixK3Wall.pure_gap_quarter_ratio
#print axioms UniformPrefixK3Wall.base3Schedule_tight
#print axioms UniformPrefixK3Wall.mod3_zero_one_no_mixed_ap3
#print axioms UniformPrefixK3Wall.parallel_mod3_pythagorean_comma
#print axioms UniformPrefixK3Wall.k3_base4_crossing_witness
#print axioms UniformPrefixK3Wall.parity_two_block_zero_gap
#print axioms UniformPrefixK3Wall.Palomar.target_pure_gap_cumulative_bound
#print axioms UniformPrefixK3Wall.Palomar.target_pure_gap_quarter_wall
#print axioms UniformPrefixK3Wall.Palomar.target_base3Schedule_tight
#print axioms UniformPrefixK3Wall.Palomar.target_mod3_zero_one_no_mixed_ap3
#print axioms UniformPrefixK3Wall.Palomar.target_parallel_mod3_pythagorean_comma
#print axioms UniformPrefixK3Wall.Palomar.target_k3_base4_crossing_witness
#print axioms UniformPrefixK3Wall.Palomar.target_parity_two_block_zero_gap

#print axioms IntegerGap.glues_iff
#print axioms IntegerGap.exact_test
#print axioms IntegerGap.boundary
#print axioms IntegerGap.exact_slack
#print axioms IntegerGap.zero_loss
#print axioms IntegerGap.equality
#print axioms IntegerGap.attained
#print axioms IntegerGap.universal_test
#print axioms IntegerGap.finite_bound
#print axioms IntegerGap.growth
#print axioms IntegerGap.uniform_bound
#print axioms IntegerGap.sharp_above
#print axioms IntegerGap.third_bound
#print axioms IntegerGap.third_attained

-- The supplement must use the same progression-free predicate as the main proof.
example (A : Nat → Prop) :
    IntegerGap.Free A ↔ UniformPrefixK3Wall.IsAP3Free A := Iff.rfl

-- Pin the subset quantifiers and both integer shifts independently of Glues.
example (M G N : Nat) (hm : 1 ≤ M) (hg : M ≤ G) (hn : G < N) :
    (∀ A B : Nat → Prop, (∀ x, A x → x < M) → (∀ x, B x → G ≤ x ∧ x < N) →
       UniformPrefixK3Wall.IsAP3Free A → UniformPrefixK3Wall.IsAP3Free B →
       UniformPrefixK3Wall.IsAP3Free (fun x => A x ∨ B x)) ↔
      2*M ≤ G+1 ∧ N+M ≤ 2*G+1 :=
  IntegerGap.universal_test M G N hm hg hn

example (s : IntegerGap.Schedule) (k j : Nat) (hj : 4*k ≤ j) :
    k * (4*IntegerGap.length s j) ≤ (k+1) * s.G j :=
  IntegerGap.uniform_bound s k j hj

example (j : Nat) :
    IntegerGap.sharp.G j < 4*IntegerGap.length IntegerGap.sharp j ↔ 2 ≤ j :=
  IntegerGap.sharp_above j

example (s : IntegerGap.Schedule) (j : Nat) :
    3 * IntegerGap.length s j ≤ s.G j :=
  IntegerGap.third_bound s j
