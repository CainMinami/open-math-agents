import OMAStatements.S_mo_220752_c2
import Mathlib

namespace W9_220752
open OMA.S_mo_220752_c2

theorem closed : IsClosed Codes := by
  have e : Codes = (⋂ x : C00, ⋂ y : C00, {N : C00 → ℝ | N (x + y) ≤ N x + N y}) ∩
      (⋂ q : ℚ, ⋂ x : C00, {N : C00 → ℝ | N (q • x) = |(q : ℝ)| * N x}) := by
    ext N; simp [Codes]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    (isClosed_iInter fun q => isClosed_iInter fun x => ?_)
  · exact isClosed_le (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))

theorem gdelta : IsGδ NormCodes := by
  have e : NormCodes = Codes ∩ ⋂ x : C00, {N : C00 → ℝ | x = 0 ∨ 0 < N x} := by
    ext N
    simp only [NormCodes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x => (em (x = 0)).imp id (fun hx => h2 x hx)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => (h2 x).resolve_left hx⟩
  rw [e]
  refine closed.isGδ.inter (IsGδ.iInter_of_isOpen fun x => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    exact isOpen_lt continuous_const (continuous_apply _)

end W9_220752

theorem OMA.solution : type_of% @OMA.S_mo_220752_c2.main :=
  ⟨W9_220752.closed, W9_220752.closed.polishSpace, W9_220752.gdelta⟩
