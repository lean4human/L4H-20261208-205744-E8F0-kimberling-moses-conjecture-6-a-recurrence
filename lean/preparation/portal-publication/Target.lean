import Mathlib.Order.Monotone.Basic

/-- Zero-indexed increasing enumerations of a partition of the positive integers,
with the complementary equation from Conjecture 6. -/
structure KimberlingMosesARecurrence.Solution (h k : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ n, 0 < a n
  b_pos : ∀ n, 0 < b n
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n, a n = b (h * n) + b (k * h * n)

/-- Kimberling–Moses Conjecture 6, §3, p. 8, the recurrence and printed initial terms for a.
The additive equality is the printed recurrence at index n + k + 2. -/
def wishpool_target_prop : Prop :=
  ∀ (h k : ℕ), 2 ≤ h → 2 ≤ k →
    ∀ (a b : ℕ → ℕ), KimberlingMosesARecurrence.Solution h k a b →
      a 0 = 2 ∧
      (∀ i, 1 ≤ i → i ≤ k → a i = i * h * (k + 1) + i + 3) ∧
      (∀ n, a (n + k + 2) + a n = a (n + k + 1) + a (n + 1))
