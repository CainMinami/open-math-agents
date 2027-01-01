import OMAStatements.S_mo_232044_c2
import Mathlib

open CategoryTheory HomotopyCategory

theorem OMA.solution : type_of% @OMA.S_mo_232044_c2.main := by
  intro R _ C D f hf
  have ht := mappingCone_triangleh_distinguished f
  constructor
  · have hq := (quotient_map_mem_quasiIso_iff f).2 hf
    rw [quasiIso_eq_trW_subcategoryAcyclic] at hq
    apply (quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).1
    exact ((subcategoryAcyclic (ModuleCat R)).trW_iff_of_distinguished _ ht).1 hq
  · rw [← Limits.IsZero.iff_id_eq_zero]
    exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences f).symm.trans
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ ht).symm
