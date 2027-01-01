import OMAStatements.S_mo_423760_c2
import Mathlib

namespace HodgeGeo

open OMA.S_mo_423760_c2

theorem c1sq_eq (q pg h11 : ℤ) : c1sq q pg h11 = 10 - 8 * q + 10 * pg - h11 := by
  unfold c1sq c2
  ring

theorem translate (q pg h11 : ℤ) : chernOK q pg h11 ↔
    (q ≤ pg ∧ 1 + q + pg ≤ h11 ∧ h11 ≤ 9 - 8 * q + 10 * pg ∧ h11 ≤ 14 - 8 * q + 8 * pg) := by
  unfold chernOK
  rw [c1sq_eq]
  unfold c2
  constructor
  · rintro ⟨h1, _, h3, h4, h5⟩
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end HodgeGeo

theorem OMA.solution : type_of% @OMA.S_mo_423760_c2.main := by
  refine ⟨HodgeGeo.translate, ?_, ?_⟩
  · intro q hq
    refine ⟨(HodgeGeo.translate _ _ _).2 ⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  · refine ⟨(HodgeGeo.translate _ _ _).2 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by norm_num, ?_⟩
    rw [HodgeGeo.c1sq_eq]
    norm_num
