-- Credit: @CainMinami
import OMAReductions.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1

open scoped Matroid

theorem OMA.solution : OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1.H2 := by
  intro α _ M k P X hX hP hdisj hunion hbasis
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun j => P j ∩ X, fun j => ?_, ?_, ?_⟩
    · exact (Matroid.isBase_restrict_iff hX).mpr (hbasis j)
    · exact fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    · rw [← Set.iUnion_inter, hunion, Set.inter_eq_right.mpr hX, Matroid.restrict_ground_eq]
  · refine ⟨fun j => P j \ X, fun j => ?_, ?_, ?_⟩
    · have hB : (M ／ X).IsBasis (P j \ X) (M.E \ X) :=
        (hP j).isBasis_ground.contract_isBasis (hbasis j) (by
          rw [Set.sdiff_union_inter]
          exact (hP j).indep)
      rwa [← Matroid.contract_ground, Matroid.isBasis_ground_iff] at hB
    · exact fun i j hij => (hdisj hij).mono Set.sdiff_subset Set.sdiff_subset
    · rw [← Set.iUnion_sdiff, hunion, Matroid.contract_ground]
  · intro U W hU hW
    obtain ⟨hUi, hUX⟩ := Matroid.restrict_indep_iff.mp hU
    obtain ⟨B, hB, hUB⟩ := hUi.subset_isBasis_of_subset hUX hX
    exact (hB.contract_indep_iff.mp hW).1.subset
      (Set.union_subset (hUB.trans Set.subset_union_right) Set.subset_union_left)
