-- corrects: mo-191601
import Mathlib

/-!
James Propp, MathOverflow 191601. For arbitrary products with repetitions,
test the finite coefficient support and constant congruences modulo the
cyclotomic polynomials of all orders dividing n. The second conclusion
gives the requested linear alternative in matrix form.
-/
namespace OMA.S_mo_191601_c2

open Polynomial

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (f : Multiset ℕ), (∀ d ∈ f, 0 < d) →
    let p := (f.map (fun d => cyclotomic d ℤ)).prod
    ((∀ i ∈ p.support, 0 ≤ p.coeff i) ∧
      (∀ d ∈ n.divisors, ∃ q : ℚ, cyclotomic d ℚ ∣ p.map (algebraMap ℤ ℚ) - C q)) ↔
    ((∀ i, 0 ≤ p.coeff i) ∧
      (∀ z : ℂ, z ^ n = 1 → ∃ q : ℚ, aeval z p = (q : ℂ)) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
          (Fintype.card ι : ℤ) = p.eval 1 ∧
          ∃ A : (Matrix ι ι ℂ)ˣ, ∀ k : ℤ,
            Matrix.trace (↑(A ^ k) : Matrix ι ι ℂ) = aeval (ζ ^ k) p) := by
  sorry

end OMA.S_mo_191601_c2
