import Target
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

private def hole (p q : ℕ) : ℕ := if q % p = 0 then 2 else 3

private theorem hole_bounds (p q : ℕ) : 2 ≤ hole p q ∧ hole p q ≤ 3 := by
  unfold hole
  split <;> omega

private def start (s q : ℕ) : ℕ := (s + 1) * q

private theorem start_step (s q : ℕ) : start s (q + 1) = start s q + (s + 1) := by
  simp [start, Nat.mul_add]

private theorem start_mono (s : ℕ) {q r : ℕ} (hqr : q ≤ r) : start s q ≤ start s r :=
  Nat.mul_le_mul_left _ hqr

private def blockA (s p q : ℕ) : ℕ := start s q + hole p q

private def blockB (s p j : ℕ) : ℕ :=
  start s (j / s) + (j % s + 1) + (if hole p (j / s) ≤ j % s + 1 then 1 else 0)

private theorem blockB_at (s p q r : ℕ) (hr : r < s) :
    blockB s p (s * q + r) = start s q + (r + 1) + (if hole p q ≤ r + 1 then 1 else 0) := by
  have hs : 0 < s := by omega
  simp [blockB, Nat.mul_add_div hs, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr]

private theorem a_bounds {s : ℕ} (hs : 2 ≤ s) (p q : ℕ) :
    start s q < blockA s p q ∧ blockA s p q ≤ start s (q + 1) := by
  rw [blockA, start_step]
  have := hole_bounds p q
  omega

private theorem b_bounds {s : ℕ} (hs : 0 < s) (p j : ℕ) :
    start s (j / s) < blockB s p j ∧ blockB s p j ≤ start s (j / s + 1) := by
  rw [blockB, start_step]
  have := Nat.mod_lt j hs
  split <;> omega

private theorem blockA_mono {s : ℕ} (hs : 2 ≤ s) (p : ℕ) : StrictMono (blockA s p) := by
  intro q r hqr
  exact ((a_bounds hs p q).2.trans (start_mono s hqr)).trans_lt (a_bounds hs p r).1

private theorem blockB_mono {s : ℕ} (hs : 0 < s) (p : ℕ) : StrictMono (blockB s p) := by
  intro j l hjl
  rcases eq_or_lt_of_le (Nat.div_le_div_right hjl.le : j / s ≤ l / s) with heq | hlt
  · have hj := Nat.div_add_mod j s
    have hl := Nat.div_add_mod l s
    rw [heq] at hj
    have hr : j % s < l % s := by omega
    simp only [blockB, heq]
    split <;> split <;> omega
  · exact ((b_bounds hs p j).2.trans (start_mono s hlt)).trans_lt (b_bounds hs p l).1

private theorem block_disjoint {s : ℕ} (hs : 2 ≤ s) (p q j : ℕ) :
    blockA s p q ≠ blockB s p j := by
  intro heq
  have ha := a_bounds hs p q
  have hb := b_bounds (by omega : 0 < s) p j
  have hq : j / s = q := by
    rcases lt_trichotomy (j / s) q with h | h | h
    · have := start_mono s (show j / s + 1 ≤ q from h)
      omega
    · exact h
    · have := start_mono s (show q + 1 ≤ j / s from h)
      omega
  simp only [blockA, blockB, hq] at heq
  split at heq <;> omega

private theorem block_covers {s : ℕ} (hs : 2 ≤ s) (p x : ℕ) (hx : 0 < x) :
    (∃ q, blockA s p q = x) ∨ (∃ j, blockB s p j = x) := by
  let q := (x - 1) / (s + 1)
  let r := (x - 1) % (s + 1) + 1
  have hr : 1 ≤ r ∧ r ≤ s + 1 := by
    have := Nat.mod_lt (x - 1) (by omega : 0 < s + 1)
    dsimp [r]
    omega
  have hx' : start s q + r = x := by
    have := Nat.div_add_mod (x - 1) (s + 1)
    dsimp [start, q, r]
    omega
  have hd := hole_bounds p q
  rcases lt_trichotomy r (hole p q) with hlt | heq | hgt
  · right
    refine ⟨s * q + (r - 1), ?_⟩
    rw [blockB_at _ _ _ _ (by omega), ite_eq_right (by omega)]
    omega
  · exact Or.inl ⟨q, by simpa only [blockA, ← heq] using hx'⟩
  · right
    refine ⟨s * q + (r - 2), ?_⟩
    rw [blockB_at _ _ _ _ (by omega), ite_eq_left (by omega)]
    omega

private theorem blockB_zero_rank {s : ℕ} (hs : 0 < s) (p q : ℕ) :
    blockB s p (s * q + 0) = start s q + 1 := by
  have := hole_bounds p q
  rw [blockB_at _ _ _ _ hs, ite_eq_right (by omega)]

private theorem blockB_large_rank {s : ℕ} (p q r : ℕ) (hr : r < s) (hr₂ : 2 ≤ r) :
    blockB s p (s * q + r) = start s q + (r + 2) := by
  have := hole_bounds p q
  rw [blockB_at _ _ _ _ hr, ite_eq_left (by omega)]
  omega

private theorem block_equation {h k : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    blockA (h * (k + 1)) (k + 1) n =
      blockB (h * (k + 1)) (k + 1) (h * n) +
      blockB (h * (k + 1)) (k + 1) (k * h * n) := by
  let p := k + 1
  let s := h * p
  let q := n / p
  let r := n % p
  change blockA s p n = blockB s p (h * n) + blockB s p (k * h * n)
  have hp : 0 < p := by dsimp [p]; omega
  have hs : 0 < s := Nat.mul_pos (by omega) hp
  have hr : r < p := Nat.mod_lt n hp
  have hn : p * q + r = n := Nat.div_add_mod n p
  have h₁ : h * n = s * q + h * r := by rw [← hn]; dsimp [s]; ring
  by_cases hzero : r = 0
  · have h₂ : k * h * n = s * (k * q) + 0 := by rw [← hn, hzero]; dsimp [s]; ring
    rw [h₁, h₂, hzero, Nat.mul_zero, blockB_zero_rank hs, blockB_zero_rank hs]
    simp only [blockA, hole, show n % p = 0 from hzero, ite_eq_left, start]
    have hq : n = q + k * q := by
      dsimp [p] at hn
      rw [hzero, Nat.add_mul, Nat.one_mul, Nat.add_zero] at hn
      omega
    rw [hq]
    ring
  · let u := r - 1
    let v := p - r
    have hu : u + 1 = r := by dsimp [u]; omega
    have hv : v + r = p := by dsimp [v]; omega
    have hv₀ : 1 ≤ v := by dsimp [v]; omega
    have hvr : v < p := by dsimp [v]; omega
    have hkr : k * r = p * u + v := by
      have hvk : v + u = k := by dsimp [p] at hv; omega
      rw [← hu, Nat.mul_add, Nat.mul_one]
      dsimp [p]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h₂ : k * h * n = s * (k * q + u) + h * v := calc
      k * h * n = h * p * (k * q) + h * (k * r) := by rw [← hn]; ring
      _ = s * (k * q + u) + h * v := by rw [hkr]; dsimp [s]; ring
    have hr₂ : 2 ≤ h * r := by
      have := Nat.mul_le_mul_left h (show 1 ≤ r by omega)
      simp only [Nat.mul_one] at this
      exact hh.trans this
    have hv₂ : 2 ≤ h * v := by
      have := Nat.mul_le_mul_left h hv₀
      simp only [Nat.mul_one] at this
      exact hh.trans this
    rw [h₁, h₂,
      blockB_large_rank _ _ _ (Nat.mul_lt_mul_of_pos_left hr (by omega)) hr₂,
      blockB_large_rank _ _ _ (Nat.mul_lt_mul_of_pos_left hvr (by omega)) hv₂]
    rw [blockA, hole, ite_eq_right (show n % p ≠ 0 from hzero)]
    change (s + 1) * n + 3 =
      (s + 1) * q + (h * r + 2) + ((s + 1) * (k * q + u) + (h * v + 2))
    have hq : n = q + (k * q + u) + 1 := by
      dsimp [p] at hn
      rw [Nat.add_mul, Nat.one_mul, ← hu] at hn
      omega
    have huv : h * r + h * v = s := by
      dsimp [s]
      rw [← Nat.mul_add, Nat.add_comm r v, hv]
    rw [hq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

private theorem block_solution {h k : ℕ} (hh : 2 ≤ h) :
    KimberlingMosesARecurrence.Solution h k (blockA (h * (k + 1)) (k + 1)) (blockB (h * (k + 1)) (k + 1)) := by
  have hs : 2 ≤ h * (k + 1) := by
    have hmul := Nat.mul_le_mul_left h (show 1 ≤ k + 1 by omega)
    simp only [Nat.mul_one] at hmul
    exact hh.trans hmul
  have hs₀ : 0 < h * (k + 1) := by omega
  refine ⟨blockA_mono hs _, blockB_mono hs₀ _,
    fun i => (Nat.zero_le _).trans_lt (a_bounds hs _ i).1,
    fun j => (Nat.zero_le _).trans_lt (b_bounds hs₀ _ j).1,
    block_disjoint hs _, block_covers hs _, ?_, block_equation hh⟩
  simpa [start] using blockB_zero_rank hs₀ (k + 1) 0

-- The fixed-offset proof of TrureTuring uses the same first-disagreement method.
private theorem matching_prefix {b b' : ℕ → ℕ} (hb : StrictMono b) (hb' : StrictMono b')
    {bound : ℕ}
    (mem : ∀ x < bound, (∃ j, b j = x) ↔ (∃ j, b' j = x)) :
    ∀ j, b j < bound → b j = b' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨i, hi⟩ := (mem (b' j) (hlt.trans hj)).mpr ⟨j, rfl⟩
      have hij : i < j := hb.lt_iff_lt.mp (hi ▸ hlt)
      have eq := ih i hij ((hb hij).trans hj)
      exact (ne_of_lt (hb' hij)) (eq.symm.trans hi)
    · by_contra! hlt
      obtain ⟨i, hi⟩ := (mem (b j) hj).mp ⟨j, rfl⟩
      have hij : i < j := hb'.lt_iff_lt.mp (hi ▸ hlt)
      have eq := ih i hij ((hb hij).trans hj)
      exact (ne_of_lt (hb hij)) (eq.trans hi)

private theorem no_smaller {h k : ℕ} {a b a' b' : ℕ → ℕ}
    (s : KimberlingMosesARecurrence.Solution h k a b) (s' : KimberlingMosesARecurrence.Solution h k a' b') {n : ℕ}
    (agree : ∀ i < n, a i = a' i) : ¬ a n < a' n := by
  intro hlt
  have prefix_mem : ∀ x < a n, (∃ j, b j = x) ↔ (∃ j, b' j = x) := by
    intro x hx
    constructor
    · rintro ⟨j, hj⟩
      rcases s'.covers x (hj ▸ s.b_pos j) with ⟨i, hi⟩ | mem
      · have hin : i < n := by
          by_contra h
          have := s'.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s.disjoint i j (by rw [agree i hin, hi, hj]))
      · exact mem
    · rintro ⟨j, hj⟩
      rcases s.covers x (hj ▸ s'.b_pos j) with ⟨i, hi⟩ | mem
      · have hin : i < n := by
          by_contra h
          have := s.a_mono.monotone (by omega : n ≤ i)
          omega
        exact False.elim (s'.disjoint i j (by rw [← agree i hin, hi, hj]))
      · exact mem
  have eqn := s.equation n
  have h₁ := s.b_pos (h * n)
  have h₂ := s.b_pos (k * h * n)
  have eq₁ := matching_prefix s.b_mono s'.b_mono prefix_mem (h * n) (by omega)
  have eq₂ := matching_prefix s.b_mono s'.b_mono prefix_mem (k * h * n) (by omega)
  rw [eqn, s'.equation n, eq₁, eq₂] at hlt
  exact (Nat.lt_irrefl _) hlt

private theorem unique_a {h k : ℕ} {a b a' b' : ℕ → ℕ}
    (s : KimberlingMosesARecurrence.Solution h k a b) (s' : KimberlingMosesARecurrence.Solution h k a' b') : a = a' := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm
      (Nat.le_of_not_gt (no_smaller s' s fun i hi => (ih i hi).symm))
      (Nat.le_of_not_gt (no_smaller s s' ih))

/-- The block construction supplies a complementary solution. -/
theorem KimberlingMosesARecurrence.exists_solution (h k : ℕ) (hh : 2 ≤ h) :
    ∃ a b : ℕ → ℕ, KimberlingMosesARecurrence.Solution h k a b :=
  ⟨_, _, block_solution hh⟩

/-- Every complementary solution has this explicit first sequence. -/
theorem KimberlingMosesARecurrence.a_formula {h k : ℕ} (hh : 2 ≤ h) {a b : ℕ → ℕ}
    (s : KimberlingMosesARecurrence.Solution h k a b) (n : ℕ) :
    a n = (h * (k + 1) + 1) * n + (if n % (k + 1) = 0 then 2 else 3) := by
  rw [unique_a s (block_solution hh)]
  rfl

/-- The defining equation also gives the missing term at index k + 1. -/
theorem KimberlingMosesARecurrence.extra_seed {h k : ℕ} (hh : 2 ≤ h) {a b : ℕ → ℕ}
    (s : KimberlingMosesARecurrence.Solution h k a b) :
    a (k + 1) = (h * (k + 1) + 1) * (k + 1) + 2 := by
  simp [KimberlingMosesARecurrence.a_formula hh s]

/-- The full recurrence and printed initial terms of Conjecture 6. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro h k hh _ a b s
  refine ⟨by simp [KimberlingMosesARecurrence.a_formula hh s], ?_, ?_⟩
  · intro i hi hik
    rw [KimberlingMosesARecurrence.a_formula hh s,
      Nat.mod_eq_of_lt (by omega : i < k + 1), ite_eq_right (by omega)]
    ring
  · intro n
    have h₁ : (n + k + 1) % (k + 1) = n % (k + 1) := by
      rw [Nat.add_assoc, Nat.add_mod_right]
    have h₂ : (n + k + 2) % (k + 1) = (n + 1) % (k + 1) := by
      rw [show n + k + 2 = n + 1 + (k + 1) by omega, Nat.add_mod_right]
    simp only [KimberlingMosesARecurrence.a_formula hh s, h₁, h₂, Nat.mul_add]
    omega
