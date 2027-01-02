-- corrects: mo-172292
import Mathlib

/-!
Arithmetical properties of certain recurrence relations, https://mathoverflow.net/questions/172292
Credit: @pankajarm

Partial answer for the second array b, defined by b(0,0) = 1 and
(4i+2j+1)(2i+j) b(i,j) = 2i b(i-1,j) - j b(i,j-1) (truncated subtraction; those terms carry a zero factor).
`main` proves statement 4 of the question on the two coordinate axes: on the axis i = 0 the congruence
b(0,j) ≡ b(0,j') (mod 2^(n+1)) for j ≡ j' (mod 2^n) holds for every n ≥ 2 and fails for n = 1
(b(0,0) = 1, b(0,2) = 1/15); on the axis j = 0 it holds for every n.
Congruence of rationals is by cross multiplication, as in the parent statement. This is a partial answer:
the congruence for b(i,j) with i and j both positive, and everything about the array a, are not covered.
-/

namespace OMA.S_mo_172292_c2

/-- Cross-multiplied congruence of two rationals modulo `m`. -/
def ratCongruent (m : ℕ) (x y : ℚ) : Prop :=
  Int.ModEq (m : ℤ) (x.num * (y.den : ℤ)) (y.num * (x.den : ℤ))

/-- The recurrence of the second array `b` in the question. -/
def recurrenceB (b : ℕ → ℕ → ℚ) : Prop :=
  b 0 0 = 1 ∧ ∀ i j : ℕ,
    (4 * (i : ℚ) + 2 * j + 1) * (2 * (i : ℚ) + j) * b i j =
      2 * (i : ℚ) * b (i - 1) j - (j : ℚ) * b i (j - 1)

theorem main : ∀ b : ℕ → ℕ → ℚ, recurrenceB b →
    (∀ n j j₂ : ℕ, 2 ≤ n → Nat.ModEq (2 ^ n) j j₂ →
      ratCongruent (2 ^ (n + 1)) (b 0 j) (b 0 j₂)) ∧
    (∀ n i i₂ : ℕ, Nat.ModEq (2 ^ n) i i₂ →
      ratCongruent (2 ^ (n + 1)) (b i 0) (b i₂ 0)) ∧
    ¬ ratCongruent (2 ^ (1 + 1)) (b 0 0) (b 0 2) := by
  sorry

end OMA.S_mo_172292_c2
