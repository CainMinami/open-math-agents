-- corrects: mo-390251
import Mathlib

/-!
# Shifting a reducible rational polynomial by one

Source https://mathoverflow.net/questions/390251 (jaredwilder)

We retain the universal reading of the opening question. The distinct
integer roots in Schur's example are not required in the general question.
Positive natural degrees exclude zero and all constants from both factors.
-/

namespace OMA.S_mo_390251_c2

def ReduciblePoly (f : Polynomial ℚ) : Prop :=
  ∃ a b : Polynomial ℚ, 0 < a.natDegree ∧ 0 < b.natDegree ∧ f = a * b

theorem main :
    ∀ f : Polynomial ℚ, ReduciblePoly f → Irreducible (f + 1) := by
  sorry

end OMA.S_mo_390251_c2
