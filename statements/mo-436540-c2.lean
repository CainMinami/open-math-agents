-- corrects: mo-436540
import Mathlib

/-!
The property in https://mathoverflow.net/questions/436540 is equivalent to
the diagonal of Spec R over Spec ℤ being a closed immersion of finite presentation.
KaehlerDifferential.ideal is the kernel of multiplication R ⊗[ℤ] R → R.
-/
namespace OMA.S_mo_436540_c2

theorem main : ∀ (R : Type) [CommRing R],
    (∃ n : ℕ, ∃ f : MvPolynomial (Fin n) ℤ →+* R,
      ∀ (B : Type) [Ring B] (g h : R →+* B), g.comp f = h.comp f → g = h) ↔
    (KaehlerDifferential.ideal ℤ R).FG := by sorry

end OMA.S_mo_436540_c2
