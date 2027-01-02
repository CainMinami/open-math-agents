import OMAReductions.R_oeis_a186267_R1

namespace OMA.R_oeis_a186267_R1_H1_R1

open OMA.S_oeis_a186267

/-- Unconditional infinitude of zeros and size/window bounds on `a n`: for every `n ≥ 14`,
`7 ≤ a n` and `3 * Nat.sqrt (a n + 6) < a n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → 7 ≤ a n ∧ 3 * Nat.sqrt (a n + 6) < a n

/-- Remaining terminal unit-decrement run condition at `a n` for `n ≥ 14`. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ j : ℕ, j ≤ 3 * Nat.sqrt (a n + 6) → u (a n - j) = (j : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a186267_R1.H1 := by
  intro h1 h2 n hn
  obtain ⟨h7, hlen⟩ := h1 n hn
  exact ⟨h7, hlen, h2 n hn⟩

end OMA.R_oeis_a186267_R1_H1_R1
