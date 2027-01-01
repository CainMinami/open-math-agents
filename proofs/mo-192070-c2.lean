import OMAStatements.S_mo_192070_c2
open Set MeasureTheory Manifold Bundle OMA.S_mo_192070_c2
open scoped ENNReal ContDiff


theorem OMA.solution : type_of% @OMA.S_mo_192070_c2.main := by
  intro n M _ _ _ _ _ _ _ _ _ _ μ _ _ _ ε hε
  let D := Metric.diam (univ : Set M)
  let U : Set (M × M) := {p | D - ε < dist p.1 p.2}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_fst.dist continuous_snd)
  have hn : U.Nonempty := by
    by_contra h
    have hd : D ≤ D - ε := by
      apply Metric.diam_le_of_forall_dist_le_of_nonempty univ_nonempty
      intro x _ y _
      exact le_of_not_gt fun hxy => h ⟨(x, y), hxy⟩
    linarith
  refine ⟨(μ.prod μ) Uᶜ, ?_, ?_⟩
  · rw [measure_compl ho.measurableSet (measure_ne_top _ _), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ho.measure_pos (μ.prod μ) hn).ne'
  intro m _ G hG
  have lengths (X : Fin m → M × M) (i : Fin m) :
      (⨅ γ ∈ G X i, pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ 0 1).toReal = dist (X i).1 (X i).2 := by
    obtain ⟨hall, γ, hg, hmin⟩ := hG X i
    rw [← ENNReal.toReal_ofReal (dist_nonneg (x := (X i).1) (y := (X i).2)),
      ← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))]
    congr 1
    apply le_antisymm
    · refine le_trans (iInf₂_le γ hg) ?_
      by_contra! h
      obtain ⟨η, hx, hy, hs, hlt⟩ := exists_lt_of_riemannianEDist_lt h
      exact (not_lt_of_ge (hmin η ⟨hx, hy, hs⟩)) hlt
    · refine le_iInf₂ fun η hη => ?_
      obtain ⟨hx, hy, hs⟩ := (hall η hη).1
      exact riemannianEDist_le_pathELength hs hx hy zero_le_one
  have bound (X : Fin m → M × M) (c : ℝ) :
      estimate n (G X) ≤ c ↔ ∀ i, dist (X i).1 (X i).2 ≤ c := by
    simp only [estimate, Finset.sup'_le_iff, lengths, Finset.mem_univ, true_implies]
  constructor
  · intro X
    apply (bound X D).2
    intro i
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  · have event : {X | ε ≤ D - estimate n (G X)} =
        Set.pi univ (fun _ : Fin m => Uᶜ) := by
      ext X
      change ε ≤ D - estimate n (G X) ↔ ∀ i ∈ (univ : Set (Fin m)), X i ∈ Uᶜ
      rw [le_sub_comm, bound]
      simp only [U, mem_compl_iff, mem_ofPred_eq, not_lt, mem_univ, true_implies]
    change Measure.pi (fun _ : Fin m => μ.prod μ) {X | ε ≤ D - estimate n (G X)} = _
    rw [event, Measure.pi_pi]
    simp
