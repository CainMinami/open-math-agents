import OMAStatements.S_mo_261373

open MeasureTheory Measure Metric ProbabilityTheory ENNReal


open Convex renaming interior_nonempty_iff_affineSpan_eq_top → I

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := λ d n _ ↦ by
  have C : Convex ℝ (OMA.S_mo_261373.meanSpace n) := by
    rintro _ ⟨P,_,a,b,rfl⟩ _ ⟨Q,_,c,e,rfl⟩ s t u v w
    let B := b.smul_measure (@ofReal_ne_top s)
    let E := e.smul_measure (@ofReal_ne_top t)
    exact ⟨_, ⟨by simp [← ofReal_add, *]⟩, (a.smul_left _).add_left (c.smul_left _), B.add_measure E, by simpa [*] using integral_add_measure B E⟩
  let h := closure_minimal (convexHull_min
    (λ _ h ↦ (mem_closure_iff_nhds_basis nhds_basis_closedBall).2 λ _ p ↦ by
      let ⟨t,m,s,a,b⟩ := exists_subset_measure_lt_top measurableSet_closedBall ((nhds_basis_closedBall.mem_measureSupport (μ:=n)).1 h _ p)
      let h := cond_isProbabilityMeasure_of_finite a.ne' b.ne
      let i := (continuousOn_id.integrableOn_of_subset_isCompact (isCompact_closedBall _ _) m s b.ne).smul_measure (inv_ne_top.2 a.ne')
      exact ⟨_,⟨_,h,cond_absolutelyContinuous,i,rfl⟩,(convex_closedBall _ _).integral_mem isClosed_closedBall (ae_cond_of_forall_mem m s) i⟩) C.closure) isClosed_closure
  refine ⟨λ _ ⟨P,_,a,b,e⟩ ↦ e ▸ (convex_convexHull _ _).closure.integral_mem isClosed_closure (a.ae_le (Trans.trans support_mem_ae ((subset_convexHull _ _).trans subset_closure))) b, h, λ x m ↦ interior_subset ?_⟩
  let h := interior_mono h m
  have y := (I C.closure).1 ⟨_, h⟩
  rw [← intrinsicClosure_eq_closure ℝ, affineSpan_intrinsicClosure, ← I C] at y
  exact C.interior_closure_eq_interior_of_nonempty_interior y ▸ h
