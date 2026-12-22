import OMAStatements.S_oeis_a347827

/-!
# Unconditional Discharge of `0 ≤ n ≤ 11` and All Infinite Families `x^4` and `2^(4k) + x^4` (oeis-a347827)

Proves unconditionally that `0 < a (x ^ 4)` for all `x : ℕ`, `0 < a (2 ^ (4 * k) + x ^ 4)` for all
`k, x : ℕ`, and `0 < a n` across every integer `0 ≤ n ≤ 11`, reducing Sun's 23-Conjecture strictly
to `12 ≤ n` outside those two infinite families.
-/

namespace OMA.R_oeis_a347827_R1

open OMA.S_oeis_a347827

/-- Positive representation counts on `x^4`, `2^(4k) + x^4`, and all `0 ≤ n ≤ 11`. -/
def H1 : Prop :=
  (∀ x : ℕ, 0 < a (x ^ 4)) ∧
  (∀ k x : ℕ, 0 < a (2 ^ (4 * k) + x ^ 4)) ∧
  (∀ n : ℕ, n ≤ 11 → 0 < a n)

/-- Positive representation counts restricted strictly to `12 ≤ n` outside `x^4` and `2^(4k) + x^4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → (¬ ∃ x : ℕ, n = x ^ 4) → (¬ ∃ k x : ℕ, n = 2 ^ (4 * k) + x ^ 4) → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347827.main := by
  rintro ⟨hf1, hf2, hsmall⟩ h2 n
  by_cases hle11 : n ≤ 11
  · exact hsmall n hle11
  · by_cases hx4 : ∃ x : ℕ, n = x ^ 4
    · obtain ⟨x, rfl⟩ := hx4; exact hf1 x
    · by_cases h2x4 : ∃ k x : ℕ, n = 2 ^ (4 * k) + x ^ 4
      · obtain ⟨k, x, rfl⟩ := h2x4; exact hf2 k x
      · exact h2 n (by omega) hx4 h2x4

end OMA.R_oeis_a347827_R1
