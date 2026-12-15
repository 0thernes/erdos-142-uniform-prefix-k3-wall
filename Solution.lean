/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — UniformPrefixK3Wall.
Discharges all 7 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice` (`[propext, Quot.sound]` only).
-/
module

public import UniformPrefixK3Wall

@[expose] public section

namespace UniformPrefixK3Wall.Palomar

def IsAP3Free (S : Nat → Prop) : Prop :=
  ∀ a b c : Nat, S a → S b → S c → a < b → b < c → a + c ≠ 2 * b

structure PureGapSchedule where
  M : Nat → Nat
  G : Nat → Nat
  h_gap_lo : ∀ i, 2 * M i ≤ G i
  h_blk_hi : ∀ i, M (i + 1) + M i ≤ 2 * G i
  h_mono   : ∀ i, G i ≤ M (i + 1)

def occupiedLen (sched : PureGapSchedule) : Nat → Nat
  | 0 => 0
  | j + 1 => occupiedLen sched j + (sched.M (j + 1) - sched.G j)

def base3Schedule : PureGapSchedule where
  M j := 3 ^ j
  G j := 2 * 3 ^ j
  h_gap_lo _ := Nat.le_refl _
  h_blk_hi i := by
    have h : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  h_mono i := by
    have h : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private def toCore (sched : PureGapSchedule) : UniformPrefixK3Wall.PureGapSchedule where
  M := sched.M
  G := sched.G
  h_gap_lo := sched.h_gap_lo
  h_blk_hi := sched.h_blk_hi
  h_mono := sched.h_mono

private theorem occupiedLen_eq (sched : PureGapSchedule) :
    ∀ j, occupiedLen sched j = UniformPrefixK3Wall.occupiedLen (toCore sched) j
  | 0 => rfl
  | j + 1 => by
    simp only [occupiedLen, UniformPrefixK3Wall.occupiedLen, toCore, occupiedLen_eq sched j]

theorem target_pure_gap_cumulative_bound (sched : PureGapSchedule) (j : Nat) :
    2 * occupiedLen sched j + sched.M 0 ≤ sched.M j := by
  rw [occupiedLen_eq]
  exact UniformPrefixK3Wall.pure_gap_cumulative_bound (toCore sched) j

theorem target_pure_gap_quarter_wall (sched : PureGapSchedule) (j : Nat) :
    4 * occupiedLen sched j + 2 * sched.M 0 ≤ sched.G j := by
  rw [occupiedLen_eq]
  exact UniformPrefixK3Wall.pure_gap_quarter_wall (toCore sched) j

theorem target_base3Schedule_tight (j : Nat) :
    4 * occupiedLen base3Schedule j + 2 = base3Schedule.G j := by
  have h : occupiedLen base3Schedule j = UniformPrefixK3Wall.occupiedLen UniformPrefixK3Wall.base3Schedule j := by
    induction j with
    | zero => rfl
    | succ k ih =>
      simp only [occupiedLen, UniformPrefixK3Wall.occupiedLen, ih]
      rfl
  rw [h]
  exact UniformPrefixK3Wall.base3Schedule_tight j

theorem target_mod3_zero_one_no_mixed_ap3 (A B : Nat → Prop)
    (hA : IsAP3Free A) (hB : IsAP3Free B)
    (hA0 : ∀ x, A x → x % 3 = 0) (hB1 : ∀ x, B x → x % 3 = 1) :
    IsAP3Free (fun x => A x ∨ B x) :=
  UniformPrefixK3Wall.mod3_zero_one_no_mixed_ap3 A B hA hB hA0 hB1

theorem target_parallel_mod3_pythagorean_comma :
    3 ^ 8 < 3 ^ 3 * 2 ^ 8 ∧ 3 ^ 5 = 243 ∧ 2 ^ 8 = 256 ∧ 243 < 256 :=
  UniformPrefixK3Wall.parallel_mod3_pythagorean_comma

theorem target_k3_base4_crossing_witness :
    let M := 2
    let S := fun x => x = 1
    let T := fun x => x = 0 ∨ x = 3
    let U := fun x => (x < M ∧ S x) ∨ (2 * M ≤ x ∧ x < 4 * M ∧ T (x - 2 * M))
    IsAP3Free S ∧ IsAP3Free T ∧ ¬ IsAP3Free U :=
  UniformPrefixK3Wall.k3_base4_crossing_witness

theorem target_parity_two_block_zero_gap (L : Nat) (A B : Nat → Prop)
    (hA : IsAP3Free A) (hB : IsAP3Free B)
    (hA_rng : ∀ x, A x → x < L ∧ x % 2 = 0)
    (hB_rng : ∀ x, B x → L ≤ x ∧ x % 2 = 1) :
    IsAP3Free (fun x => A x ∨ B x) :=
  UniformPrefixK3Wall.parity_two_block_zero_gap L A B hA hB hA_rng hB_rng

end UniformPrefixK3Wall.Palomar
