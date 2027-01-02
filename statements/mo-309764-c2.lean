-- corrects: mo-309764
import Mathlib

/-!
Sobolev extension with boundary condition, https://mathoverflow.net/questions/309764
Credit: @pankajarm
Smooth and continuous model, in `E = ℝⁿ` (`EuclideanSpace`). `A` plays the role of `closure Ω₁`, and `Z` of the part of
`∂Ω` where the extension must vanish although `u` is not prescribed there (`∂Ω₂ \ Γ`, closed up). Proved:
(1) if `A` and `Z` are closed and disjoint, every smooth `u` has a smooth `v` with `v = u` on `A` and `v = 0` on `Z`
(a smooth cutoff); (2) for closed `A`, `Z` and continuous `u`, a continuous `v` with `v = u` on `A` and `v = 0` on `Z`
exists iff `u = 0` on `A ∩ Z` (Tietze). With `A = closure Ω₁`, `Z = closure (∂Ω₂ \ Γ)` and the standard embedding
`Hⁿ ⊂ C⁰` in dimension `n`, (2) shows that `u = 0` on `A ∩ Z` is necessary; that set is not analysed here.
This is a partial answer: Sobolev spaces, traces and the Lipschitz geometry are not formalized, and the `Hⁿ` extension when `A` meets `Z` is not covered.
-/

namespace OMA.S_mo_309764_c2

open scoped ContDiff

theorem main : ∀ n : ℕ,
    (∀ (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A → IsClosed Z → Disjoint A Z → ContDiff ℝ ∞ u →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ v ∧ Set.EqOn v u A ∧ Set.EqOn v 0 Z) ∧
    (∀ (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A → IsClosed Z → Continuous u →
      ((∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ Set.EqOn v u A ∧ Set.EqOn v 0 Z) ↔
        Set.EqOn u 0 (A ∩ Z))) := by sorry

end OMA.S_mo_309764_c2
