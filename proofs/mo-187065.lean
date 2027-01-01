import OMAStatements.S_mo_187065

open OMA.S_mo_187065 Set

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨λ P _ ↦ ?_, λ N ↦ ?_⟩
  · have : (0 : ℤ) ≤ i P * v P := by positivity
    grind [invariant]
  · let R := Icc (0 : ℝ) (N+1) ×ˢ Icc (0 : ℝ) 1
    have hi : lattice ⁻¹' interior R = ∅ := by
      rw [interior_prod_eq]
      ext p
      simp [lattice]
      norm_cast
      grind
    have hv : lattice ⁻¹' frontier R = Finset.Icc (0 : ℤ × ℤ) (N + 1, 1) := by
      rw [frontier, preimage_sdiff, hi, (isClosed_Icc.prod isClosed_Icc).closure_eq]
      ext p
      simp [lattice]
      norm_cast
    refine ⟨R, ⟨by simp [R, interior_prod_eq, -Icc_prod_Icc]; positivity, {0, ((N:ℤ)+1, 0), (0, 1), ((N:ℤ)+1, 1)}, ?_⟩, by simp [invariant, i, hi], ?_, ?_⟩
    · trans convexHull ℝ ({0, (N:ℝ)+1} ×ˢ {0, (1:ℝ)})
      · simp (disch := positivity) [R, convexHull_prod, convexHull_pair, segment_eq_Icc]
      · congr
        ext p
        simp [lattice]
        grind
    · simp [v,hv,-Finset.coe_Icc,Finset.card_Icc_prod]
      omega
    · simp [R, MeasureTheory.Measure.volume_eq_prod, ENNReal.ofReal_add, -Icc_prod_Icc]
