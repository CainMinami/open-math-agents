-- corrects: mo-85957
import Mathlib

/-!
Complexity of computing the minimum degree of a faithful linear representation of a finite group,
https://mathoverflow.net/questions/85957
Credit: @pankajarm
The degree-one case of the decision problem: a finite group G has a faithful complex representation of
degree 1 (an injective hom G → GL₁(ℂ)) iff G is cyclic, so that case is decided by a cyclicity test.
This is a partial answer: higher degrees and the complexity questions (a), (b) are not covered.
-/

namespace OMA.S_mo_85957_c2

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    (∃ ρ : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ, Function.Injective ρ) ↔ IsCyclic G := by sorry

end OMA.S_mo_85957_c2
