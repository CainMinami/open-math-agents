-- corrects: oeis-a188571
import Mathlib

/-!
OEIS A188571 (https://oeis.org/A188571), Clark Kimberling, Oct 23 2024.
We address both general claims. The accompanying numerical table is
inconsistent with the entry, as witnessed here by the actual tail for 2.
Indices include zero. The range equality requires all qualifying indices.
-/

namespace OMA.S_oeis_a188571_c2
/-- Multiplication by `1 + √2 + √3` in the basis `(1, √2, √3, √6)` of `ℤ[√2, √3]`. -/
def quadStep (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + v.2.1 + 3 * v.2.2.2, v.1 + v.2.2.1 + 2 * v.2.2.2,
    v.2.1 + v.2.2.1 + v.2.2.2)

/-- Coordinates of `(1 + √2 + √3)^n` in the basis `(1, √2, √3, √6)`. -/
def quadPow : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 => quadStep (quadPow n)

/-- A188571: the coefficient of `√2` in `(1 + √2 + √3)^n`. -/
def a (n : ℕ) : ℤ := (quadPow n).2.1

theorem main :
    (∀ p : ℕ, Nat.Prime p →
      Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} ∧
      ∃ K : ℕ → ℕ, StrictMono K ∧ Set.range K = {n | (p : ℤ) ∣ a n} ∧
        ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N,
          K (i + T + 1) - K (i + T) = K (i + 1) - K i) ∧
    (∀ n : ℕ, (2 : ℤ) ∣ a n ↔ n ≠ 1) := by
  sorry

end OMA.S_oeis_a188571_c2
