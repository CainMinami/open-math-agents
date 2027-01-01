import OMAReductions.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1

/-! Select the last alignment strictly before the given cutoff. -/
open OeisA166944

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro r hr
  let s := (Finset.range r).filter (fun i => i%2 = 1 ∧ a (i+1) = 2*i)
  have h : 139 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by decide,?_⟩
    exact OMA.R_OeisA166944_conjecture_R1_H2_R1.a_140
  let p := s.max' ⟨139,h⟩
  obtain ⟨hp,ho,he⟩ := Finset.mem_filter.mp (s.max'_mem ⟨139,h⟩)
  refine ⟨p,Finset.le_max' s 139 h,Finset.mem_range.mp hp,ho,he,?_⟩
  intro t ht hot het
  by_contra! hu
  have hmem : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,hot,het⟩
  exact ht.not_ge (Finset.le_max' s t hmem)

