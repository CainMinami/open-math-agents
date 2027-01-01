-- corrects: mo-350645
import Mathlib

/-!
# When are complex polynomial maps surjective?

https://mathoverflow.net/questions/350645

We give a necessary and sufficient algebraic criterion for every map in
the question. A value is omitted exactly when the differences between
the components and the prescribed coordinates generate the unit ideal.
Thus the obstruction is a polynomial identity expressing 1 in that ideal.
-/

namespace OMA.S_mo_350645_c2

open MvPolynomial

theorem main :
    ∀ (p q : ℕ), 0 < q → q ≤ p → ∀ (f : Fin q → MvPolynomial (Fin p) ℂ),
      Function.Surjective (fun (x : Fin p → ℂ) i => eval x (f i)) ↔
        ∀ y : Fin q → ℂ, (1 : MvPolynomial (Fin p) ℂ) ∉
          Ideal.span (Set.range (fun i => f i - C (y i))) := by sorry

end OMA.S_mo_350645_c2
