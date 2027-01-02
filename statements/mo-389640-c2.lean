-- corrects: mo-389640
import Mathlib

/-!
Four-dimensional generalization of Lens space through the gluing of solid 3-tori,
https://mathoverflow.net/questions/389640
Credit: @pankajarm
Background result: the algebraic step of Will Sawin's comment (Euclid's algorithm in SL_2(Z)).
For all integers p, p' some M in SL_2(Z) sends the longitude coefficients (p, p') to
(gcd(p, p'), 0), and gcd(p, p') is the only g ≥ 0 with (p, p') ↦ (g, 0) for some M in SL_2(Z),
so the lens space parameter is well defined. The topology (the glued 4-manifold being
L(gcd(p, p'), q) × S^1) is not covered.
-/

namespace OMA.S_mo_389640_c2

theorem main : ∀ p p' : ℤ,
    (∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![p, p'] = ![(Int.gcd p p' : ℤ), 0]) ∧
    ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : ℤ), 0 ≤ g →
      (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![p, p'] = ![g, 0] → g = Int.gcd p p' := by
  sorry

end OMA.S_mo_389640_c2
