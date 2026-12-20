module
-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026. Finite endpoint analysis, Lean 4.35.0.
set_option autoImplicit false
namespace IntegerGap
@[expose] public section

/-- The two possible order patterns of a strictly increasing crossing triple.
The old interval is [0,M), the new interval [G,N). -/
def Cross (M G N : Nat) : Prop :=
  ∃ a b c : Nat, a < b ∧ b < c ∧ a + c = 2*b ∧
    ((b < M ∧ G ≤ c ∧ c < N) ∨ (a < M ∧ G ≤ b ∧ c < N))

/-- Tight endpoint test, even when the old or the new interval is a singleton. -/
theorem exact_test (M G N : Nat) (hm : 1 ≤ M) (hg : M ≤ G) (hn : G < N) :
    ¬ Cross M G N ↔ 2*M ≤ G+1 ∧ N+M ≤ 2*G+1 := by
  constructor
  · intro h
    constructor
    · by_cases h1 : 2*M ≤ G+1
      · exact h1
      · exfalso
        apply h
        refine ⟨2*(M-1)-G, M-1, G, ?_, ?_, ?_, Or.inl ⟨?_, Nat.le_refl _, hn⟩⟩ <;> omega
    · by_cases h2 : N+M ≤ 2*G+1
      · exact h2
      · exfalso
        apply h
        refine ⟨M-1, G, 2*G-(M-1), ?_, ?_, ?_, Or.inr ⟨?_, Nat.le_refl _, ?_⟩⟩ <;> omega
  · rintro ⟨hl, hu⟩ ⟨a,b,c,hab,hbc,he,hor⟩
    rcases hor with h | h <;> omega

/-- A concrete legal crossing-free placement missed by both unshifted tests. -/
theorem boundary : ¬ Cross 2 3 5 ∧ ¬ (2*2 ≤ 3) ∧ ¬ (5+2 ≤ 2*3) := by
  exact ⟨(exact_test 2 3 5 (by decide) (by decide) (by decide)).mpr (by decide),
    by decide, by decide⟩

structure Schedule where
  M : Nat → Nat
  G : Nat → Nat
  positive : ∀ i, 1 ≤ M i
  gap : ∀ i, M i ≤ G i
  next : ∀ i, G i < M (i+1)
  safe : ∀ i, ¬ Cross (M i) (G i) (M (i+1))

def length (s : Schedule) : Nat → Nat
  | 0 => 0
  | j+1 => length s j + (s.M (j+1) - s.G j)

def loss (s : Schedule) : Nat → Nat
  | 0 => 0
  | j+1 => loss s j + (2*s.G j + 1 - (s.M (j+1) + s.M j))

theorem conditions (s : Schedule) (j : Nat) :
    2*s.M j ≤ s.G j+1 ∧ s.M (j+1)+s.M j ≤ 2*s.G j+1 :=
  (exact_test _ _ _ (s.positive j) (s.gap j) (s.next j)).mp (s.safe j)

theorem telescope (s : Schedule) (j : Nat) :
    2*length s j + s.M 0 + loss s j = s.M j + j := by
  induction j with
  | zero => simp [length, loss]
  | succ j ih =>
    have u := (conditions s j).2
    have v := s.next j
    rw [length, loss]
    omega

theorem exact_slack (s : Schedule) (j : Nat) :
    4*length s j + 2*s.M 0 + 2*loss s j + (s.G j + 1 - 2*s.M j) =
      s.G j + 1 + 2*j := by
  have t := telescope s j
  have h := (conditions s j).1
  omega

theorem zero_loss (s : Schedule) (j : Nat) :
    loss s j = 0 ↔ ∀ i, i < j → s.M (i+1) + s.M i = 2*s.G i + 1 := by
  induction j with
  | zero => simp [loss]
  | succ j ih =>
    rw [loss]
    have hu := (conditions s j).2
    constructor
    · intro h i hi
      by_cases hij : i=j
      · subst i; omega
      · exact ih.mp (by omega) i (by omega)
    · intro h
      have a := ih.mpr (fun i hi => h i (by omega))
      have b := h j (by omega)
      omega

theorem equality (s : Schedule) (j : Nat) :
    4*length s j + 2*s.M 0 = s.G j + 1 + 2*j ↔
      s.G j + 1 = 2*s.M j ∧ ∀ i, i < j → s.M (i+1)+s.M i = 2*s.G i+1 := by
  rw [← zero_loss]
  have hs := exact_slack s j
  have hg := (conditions s j).1
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h, h'⟩
    omega

def horizon (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => 3*horizon m j-1

theorem horizon_lb (m : Nat) (hm : 1 ≤ m) (j : Nat) : 1 ≤ horizon m j := by
  induction j with
  | zero => exact hm
  | succ j ih => rw [horizon]; omega

def extremal (m : Nat) (hm : 1 ≤ m) : Schedule where
  M := horizon m
  G := fun i => 2*horizon m i-1
  positive i := by have h := horizon_lb m hm i; omega
  gap i := by have h := horizon_lb m hm i; omega
  next i := by have h := horizon_lb m hm i; rw [show horizon m (i+1) = 3*horizon m i-1 from rfl]; omega
  safe i := by
    have h := horizon_lb m hm i
    rw [show horizon m (i+1) = 3*horizon m i-1 from rfl]
    exact (exact_test _ _ _ (by omega) (by omega) (by omega)).mpr (by constructor <;> omega)

def sharp : Schedule := extremal 2 (by decide)

theorem attained (j : Nat) :
    4*length sharp j + 4 = sharp.G j + 1 + 2*j := by
  change 4*length sharp j + 2*sharp.M 0 = _
  apply (equality sharp j).mpr
  constructor
  · change 2*horizon 2 j-1+1 = 2*horizon 2 j
    have h := horizon_lb 2 (by decide) j
    omega
  · intro i _
    change horizon 2 (i+1) + horizon 2 i = 2*(2*horizon 2 i-1)+1
    have h := horizon_lb 2 (by decide) i
    rw [show horizon 2 (i+1) = 3*horizon 2 i-1 from rfl]
    omega

/-- A set of natural numbers free of strictly increasing three-term progressions. -/
def Free (S : Nat → Prop) : Prop :=
  ∀ a b c : Nat, S a → S b → S c → a < b → b < c → a + c ≠ 2 * b

def Glues (M G N : Nat) : Prop :=
  ∀ A B : Nat → Prop, (∀ x, A x → x < M) → (∀ x, B x → G ≤ x ∧ x < N) →
    Free A → Free B → Free (fun x => A x ∨ B x)

private theorem pair_free (u v : Nat) : Free (fun x => x = u ∨ x = v) := by
  intro a b c ha hb hc hab hbc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> omega

private theorem single_free (u : Nat) : Free (fun x => x = u) := by
  intro a b c ha hb hc hab hbc
  omega

/-- A crossing is precisely what can spoil a union of two internally safe pieces. -/
theorem glues_iff (M G N : Nat) (hg : M ≤ G) :
    Glues M G N ↔ ¬ Cross M G N := by
  constructor
  · rintro h ⟨a,b,c,hab,hbc,he,parts⟩
    rcases parts with ⟨hbm,hgc,hcn⟩ | ⟨ham,hgb,hcn⟩
    · exact h (fun x => x = a ∨ x = b) (fun x => x = c)
        (by intro x hx; rcases hx with rfl|rfl <;> omega) (by intro x hx; subst x; constructor <;> omega)
        (pair_free a b) (single_free c) a b c (.inl (.inl rfl)) (.inl (.inr rfl))
        (.inr rfl) hab hbc he
    · exact h (fun x => x = a) (fun x => x = b ∨ x = c)
        (by intro x hx; subst x; exact ham) (by intro x hx; rcases hx with rfl|rfl <;> constructor <;> omega)
        (single_free a) (pair_free b c) a b c (.inl rfl) (.inr (.inl rfl))
        (.inr (.inr rfl)) hab hbc he
  · intro safe A B left right fa fb a b c ha hb hc hab hbc he
    rcases hb with hb|hb
    · have bm := left b hb
      rcases ha with ha|ha
      · rcases hc with hc|hc
        · exact fa a b c ha hb hc hab hbc he
        · exact safe ⟨a,b,c,hab,hbc,he,.inl ⟨bm,right c hc⟩⟩
      · have := right a ha
        omega
    · have gb := right b hb
      rcases hc with hc|hc
      · have := left c hc
        omega
      · rcases ha with ha|ha
        · exact safe ⟨a,b,c,hab,hbc,he,.inr ⟨left a ha,gb.1,(right c hc).2⟩⟩
        · exact fb a b c ha hb hc hab hbc he

theorem universal_test (M G N : Nat) (hm : 1 ≤ M) (hg : M ≤ G) (hn : G < N) :
    Glues M G N ↔ 2*M ≤ G+1 ∧ N+M ≤ 2*G+1 :=
  (glues_iff M G N hg).trans (exact_test M G N hm hg hn)

theorem finite_bound (s : Schedule) (j : Nat) :
    4*length s j + 2*s.M 0 ≤ s.G j + 1 + 2*j := by
  have := exact_slack s j
  omega

/-- Elementary growth estimate, avoiding real logarithms. -/
theorem growth (s : Schedule) (j : Nat) : j*j + 1 ≤ 2*s.M j := by
  induction j with
  | zero => have := s.positive 0; omega
  | succ j ih =>
    have gap := (conditions s j).1
    have nxt := s.next j
    have pos := s.positive j
    have step : 2*s.M j ≤ s.M (j+1) := by omega
    have g0 := (conditions s 0).1
    have n0 : s.G 0 < s.M 1 := s.next 0
    have p0 := s.positive 0
    have min1 : 2 ≤ s.M 1 := by omega
    by_cases h : 3 ≤ j
    · have := Nat.mul_le_mul_right j h
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases cases with rfl|rfl|rfl <;> omega

/-- For k > 0 this gives a uniform upper estimate of 1/4 + 1/(4k) after 4k steps. -/
theorem uniform_bound (s : Schedule) (k j : Nat) (hj : 4*k ≤ j) :
    k * (4*length s j) ≤ (k+1) * s.G j := by
  have t := finite_bound s j
  have p := s.positive 0
  have t' : 4*length s j ≤ s.G j + 2*j := by omega
  have a := Nat.mul_le_mul_left k t'
  have b := Nat.mul_le_mul_right j hj
  have c := growth s j
  have d := s.gap j
  rw [Nat.mul_add, Nat.mul_left_comm k 2 j] at a
  rw [Nat.mul_assoc] at b
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem sharp_above (j : Nat) : sharp.G j < 4*length sharp j ↔ 2 ≤ j := by
  have := attained j
  constructor <;> intro h <;> omega

/-- The sharp finite ceiling over all positive, nonempty exact schedules. -/
theorem third_bound (s : Schedule) (j : Nat) : 3*length s j ≤ s.G j := by
  have linear (i : Nat) : 3*i ≤ s.M i + 1 ∨ (i = 2 ∧ 4 ≤ s.M i) := by
    induction i with
    | zero => left; omega
    | succ i ih =>
      have h := (conditions s i).1
      have n := s.next i
      have p := s.positive i
      have step : 2*s.M i ≤ s.M (i+1) := by omega
      by_cases hi : i = 1
      · right
        rcases ih with ih|ih <;> constructor <;> omega
      · left
        rcases ih with ih|ih <;> omega
  have h := (conditions s j).1
  have p := s.positive 0
  have t := telescope s j
  rcases linear j with hj|hj <;> omega

/-- The first step from a singleton already has ratio 1/3. -/
theorem third_attained :
    ∃ s : Schedule, s.G 1 = 3 ∧ length s 1 = 1 := by
  exact ⟨extremal 1 (by decide), rfl, rfl⟩

end
end IntegerGap
