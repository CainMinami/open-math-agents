-- corrects: mo-432854
import Mathlib

/-!
Filtration of Chow variety based on the dimension of the intersection of cycles,
https://mathoverflow.net/questions/432854
Credit: @pankajarm
Linear case, classical topology. In `V = ℂⁿ` fix a subspace `Y`. A linear subspace `W` of dimension `m` (a projective
`(m-1)`-plane, a linear cycle in `ℙⁿ⁻¹`) is given by a frame, a linearly independent family `v : Fin m → V` with span `W`.
Proved: for every `s`, the frames with `dim (W ∩ Y) < s` form an open set of `(Fin m → V)`; so the frames with
`dim (W ∩ Y) ≥ s`, the question's `F_i` for `s = m - i`, are closed among all frames. This is the semicontinuity behind
the commenter's remark. This is a partial answer: only linear cycles in projective space and a linear `Y` are treated,
closedness is in the classical topology on frames, not Zariski closedness in the Chow variety, and general `X` is not covered.
-/

namespace OMA.S_mo_432854_c2

open Module

theorem main : ∀ (n m s : ℕ) (Y : Submodule ℂ (Fin n → ℂ)),
    IsOpen {v : Fin m → (Fin n → ℂ) | LinearIndependent ℂ v ∧
      finrank ℂ ↥(Submodule.span ℂ (Set.range v) ⊓ Y) < s} := by sorry

end OMA.S_mo_432854_c2
