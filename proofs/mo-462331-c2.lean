import OMAStatements.S_mo_462331_c2

open Filter Topology OMA.S_mo_462331_c2

private lemma neBot_nhdsWithin_Iio_of_hasJump {T : ℝ} {f : Set.Icc (0 : ℝ) T → ℝ}
    (hf : Cadlag T f) {t : Set.Icc (0 : ℝ) T} (ht : HasJump T f t) :
    (nhdsWithin t (Set.Iio t)).NeBot := by
  have ht0 : (0 : ℝ) < t.1 := by
    by_contra hle
    have h0 : t.1 = 0 := le_antisymm (not_lt.mp hle) t.2.1
    apply ht
    have hIci : Set.Ici t = Set.univ := by
      ext s
      simp only [Set.mem_Ici, Set.mem_univ, iff_true]
      exact Subtype.mk_le_mk.mpr (h0.symm ▸ s.2.1)
    have hc := hf.1 t
    rw [hIci, continuousWithinAt_univ] at hc
    exact hc
  rw [nhdsWithin_neBot]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  set δ : ℝ := min (t.1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht0) (half_pos hε)
  have hmem : t.1 - δ ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨?_, ?_⟩
    · have : δ ≤ t.1 / 2 := min_le_left _ _
      linarith
    · linarith [t.2.2]
  refine ⟨⟨t.1 - δ, hmem⟩, ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have : δ ≤ ε / 2 := min_le_right _ _
    rw [show t.1 - δ - t.1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    linarith
  · change (t.1 - δ : ℝ) < t.1
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_462331_c2.main := by
  intro T _ f fs hf _ lam hmono hU hL t ht
  refine ⟨fun n => lam n t, ?_, ?_, ?_, ?_⟩
  · exact tendsto_subtype_rng.mpr (hL.tendsto_at t)
  · by_contra hc
    rw [Filter.not_eventually] at hc
    apply ht
    apply continuousAt_of_locally_uniform_approx_of_continuousAt
    intro u hu
    obtain ⟨n, hn1, hn2⟩ := (hc.and_eventually (hU u hu)).exists
    refine ⟨Set.univ, Filter.univ_mem, fun s => fs n (lam n s), ?_, fun y _ => hn2 y⟩
    exact ContinuousAt.comp (f := lam n) (not_not.mp hn1) (lam n).continuous.continuousAt
  · exact hU.tendsto_at t
  · intro a as ha has
    have : (nhdsWithin t (Set.Iio t)).NeBot := neBot_nhdsWithin_Iio_of_hasJump hf ht
    have has_lim : Tendsto as atTop (nhds a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hU' := Metric.tendstoUniformly_iff.mp hU (ε / 3) (by linarith)
      rw [Filter.eventually_atTop] at hU'
      obtain ⟨N, hN⟩ := hU'
      refine ⟨N, fun n hn => ?_⟩
      have hcomp : Tendsto (fun s => fs n (lam n s)) (nhdsWithin t (Set.Iio t)) (nhds (as n)) := by
        refine (has n).comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (lam n).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact hmono n hs
      have h1 : ∀ᶠ s in nhdsWithin t (Set.Iio t), dist (fs n (lam n s)) (as n) < ε / 3 :=
        (Metric.tendsto_nhds.mp hcomp) (ε / 3) (by linarith)
      have h2 : ∀ᶠ s in nhdsWithin t (Set.Iio t), dist (f s) a < ε / 3 :=
        (Metric.tendsto_nhds.mp ha) (ε / 3) (by linarith)
      obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
      have h3 : dist (f s) (fs n (lam n s)) < ε / 3 := hN n hn s
      linarith [dist_triangle (as n) (fs n (lam n s)) a,
        dist_triangle (fs n (lam n s)) (f s) a,
        dist_comm (as n) (fs n (lam n s)),
        dist_comm (fs n (lam n s)) (f s)]
    exact ⟨has_lim, (hU.tendsto_at t).sub has_lim⟩
