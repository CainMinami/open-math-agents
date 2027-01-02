-- corrects: mo-339869
import Mathlib

/-!
Classification of one dimensional (non-commutative) formal group laws over k[ε]/(εⁿ),
https://mathoverflow.net/questions/339869
Credit: @pankajarm
Case `n = 2`, deformations of the additive law. For a commutative ring `k` and a polynomial `f(X,Y)` over `k`,
let `F(X,Y) = X + Y + ε f(X,Y)` over `k[ε]/(ε²)` (Mathlib's `DualNumber k`). `main` proves: `F` is a formal group
law (associative, with `F(X,0) = X = F(0,X)`) if and only if `f` is a 2-cocycle, i.e.
`f(X,Y) + f(X+Y,Z) = f(X,Y+Z) + f(Y,Z)` and `f(X,0) = 0 = f(0,X)` over `k`; and `F` is commutative if and only if
`f(X,Y) = f(Y,X)`. The asker's example is the case `f = X Y^p`. This is
a partial answer: laws whose reduction mod `ε` is not additive, power series `f`, the classification up to
isomorphism, and `n > 2` are not covered.
-/

namespace OMA.S_mo_339869_c2

open MvPolynomial

/-- `f(a, b)` over `k`. -/
noncomputable def evk {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k) (a b : MvPolynomial (Fin 3) k) :
    MvPolynomial (Fin 3) k := aeval ![a, b] f

/-- `F(a, b) = a + b + ε f(a, b)` over `k[ε]/(ε²)`. -/
noncomputable def law {k : Type} [CommRing k] (f : MvPolynomial (Fin 2) k)
    (a b : MvPolynomial (Fin 3) (DualNumber k)) : MvPolynomial (Fin 3) (DualNumber k) :=
  a + b + C DualNumber.eps * aeval ![a, b] (map (algebraMap k (DualNumber k)) f)

theorem main : ∀ (k : Type) [CommRing k] (f : MvPolynomial (Fin 2) k),
    ((law f (law f (X 0) (X 1)) (X 2) = law f (X 0) (law f (X 1) (X 2)) ∧
        law f (X 0) 0 = X 0 ∧ law f 0 (X 0) = X 0) ↔
      (evk f (X 0) (X 1) + evk f (X 0 + X 1) (X 2) = evk f (X 0) (X 1 + X 2) + evk f (X 1) (X 2) ∧
        evk f (X 0) 0 = 0 ∧ evk f 0 (X 0) = 0)) ∧
    (law f (X 0) (X 1) = law f (X 1) (X 0) ↔ evk f (X 0) (X 1) = evk f (X 1) (X 0)) := by sorry

end OMA.S_mo_339869_c2
