-- corrects: oeis-a341723
import Mathlib
namespace OMA.S_oeis_a341723_c2
open Polynomial

/-! Shannon and Ollerton, A note on Ledin's summation problem, (2.1), (3.1), Table 2.
Matching the two Fibonacci coefficients in consecutive partial sums gives
P₂(X) = P₁(X-1) and P₁(X) + P₁(X+1) - P₁(X-1) = (X+1)^n.
Iterate this last equation from zero. Each shift difference lowers degree. -/
noncomputable def approxP (n : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | r + 1 => (X + 1)^n - (taylor 1 (approxP n r) - taylor (-1) (approxP n r))

noncomputable def P₁ (n : ℕ) := approxP n (n + 1)
noncomputable def P₂ (n : ℕ) := taylor (-1) (P₁ n)
noncomputable def T (n k : ℕ) := (P₁ n).coeff k

theorem main :
    (∀ n t : ℕ, (∑ i ∈ Finset.range t, ((i : ℤ) + 1)^n * Nat.fib (i+1)) =
      (P₁ n).eval (t : ℤ) * Nat.fib t + (P₂ n).eval (t : ℤ) * Nat.fib (t+1) -
        (P₂ n).eval 0) ∧
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → (p : ℤ) ∣ T p k) ∧
    (∀ m k : ℕ, 0 < k → k < 2 ^ m → Odd k → ((2 ^ m : ℕ) : ℤ) ∣ T (2 ^ m) k) := by sorry

end OMA.S_oeis_a341723_c2
