-- corrects: mo-268138
import Mathlib

/-!
Algorithm for holonomic sequence, https://mathoverflow.net/questions/268138
Credit: @pankajarm
Partial answer: an integrality test for one class of P-recursive sequences of order one, the factorial ratios
`u n = ∏ (a i * n)! / ∏ (b j * n)!` with positive integers `a i`, `b j` and `∑ a i = ∑ b j` (Landau's criterion).
Let `L > 0` be a common multiple of all `a i` and `b j`. Then all `u n` are integers if and only if
`∑ ⌊b j * t / L⌋ ≤ ∑ ⌊a i * t / L⌋` for the finitely many integers `0 ≤ t < L`.
The first part gives the recurrence `u (n + 1) = P n * u n` with an explicit rational function `P`.
The question for general P-recursive sequences is left open here.
-/

namespace OMA.S_mo_268138_c2

open Nat

/-- The product of the factorials `(a * n)!` for `a` in the list `A`. -/
def factProd (A : List ℕ) (n : ℕ) : ℕ := (A.map fun a => (a * n)!).prod

/-- The factorial ratio sequence of the lists `A` and `B`. -/
def u (A B : List ℕ) (n : ℕ) : ℚ := (factProd A n : ℚ) / (factProd B n : ℚ)

/-- The product of the polynomials `(a n + 1) (a n + 2) ... (a n + a)` for `a` in the list `A`. -/
def stepPoly (A : List ℕ) (n : ℕ) : ℚ :=
  (A.map fun a => ∏ i ∈ Finset.range a, ((a : ℚ) * n + i + 1)).prod

theorem main : ∀ (A B : List ℕ) (L : ℕ), 0 < L → (∀ a ∈ A, a ∣ L) → (∀ b ∈ B, b ∣ L) → A.sum = B.sum →
    (u A B 0 = 1 ∧ ∀ n, u A B (n + 1) = stepPoly A n / stepPoly B n * u A B n) ∧
    ((∀ n, ∃ z : ℤ, u A B n = z) ↔
      ∀ t < L, (B.map fun b => b * t / L).sum ≤ (A.map fun a => a * t / L).sum) := by sorry

end OMA.S_mo_268138_c2
