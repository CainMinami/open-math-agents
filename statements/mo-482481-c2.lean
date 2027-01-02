-- corrects: mo-482481
import Mathlib

/-!
For https://mathoverflow.net/questions/482481, compute the characteristic polynomial
of the commutator operator from the coefficients of p = charpoly A alone.
In F[x][y], the outer variable is y and the inner variable is x.
The Sylvester determinant of p(y) and p(y+x) works over the original field,
including when p does not split or has repeated roots.
-/

namespace OMA.S_mo_482481_c2

open Polynomial

theorem main : ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    (LinearMap.mulLeft F A - LinearMap.mulRight F A).charpoly =
      let p : F[X][X] := A.charpoly.map C
      p.resultant (p.comp (X + C X)) n n := by sorry

end OMA.S_mo_482481_c2
