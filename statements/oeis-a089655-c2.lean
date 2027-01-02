-- corrects: oeis-a089655
import Mathlib

/-!
OEIS A089655 (https://oeis.org/A089655).
The initial denominator a(1) = 1 is separate. For each n ≥ 2 the finite test
defines A(n) as a least rational above 1. The conjecture extends integrality
to every positive k for this same A(n).
-/
namespace OMA.S_oeis_a089655_c2

def integralAt (n : ℕ) (q : ℚ) (k : ℕ) : Prop :=
  ∃ z : ℤ, q * ((n : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) = (z : ℚ)

def candidates (n : ℕ) : Set ℚ :=
  {q | 1 < q ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 200 → integralAt n q k}

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ A : ℚ, IsLeast (candidates n) A ∧
      ∀ k : ℕ, 1 ≤ k → integralAt n A k := by sorry

end OMA.S_oeis_a089655_c2
