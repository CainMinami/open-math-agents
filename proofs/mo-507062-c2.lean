import OMAStatements.S_mo_507062_c2

open Filter Topology OMA.S_mo_507062_c2

theorem OMA.solution : type_of% @OMA.S_mo_507062_c2.main := by
  intro n F A b X hstrict _ hbounded hdec t ht
  obtain ⟨c, hc⟩ := hstrict
  have ht0 : 0 < t := by linarith
  have hA (i : Fin F) := (A i).continuous_of_finiteDimensional
  have hY : IsCompact (poly A b) := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    refine ⟨?_, hbounded⟩
    unfold poly
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hA i) continuous_const
  let B := fun (s : Fin F → ℝ) (i : Fin F) => t * b i * (1 + s i)
  have hB (i : Fin F) : Continuous fun s => B s i := by
    unfold B
    fun_prop
  have hzero (i : Fin F) : B 0 i = t * b i := by simp [B]
  -- All nearby polytopes lie in (t+1)Y - c.
  let K := (fun y : Point n => (t + 1) • y - c) '' poly A b
  have hK : IsCompact K := hY.image (by fun_prop)
  have hbound : ∀ᶠ s in 𝓝 (0 : Fin F → ℝ), poly A (B s) ⊆ K := by
    have hsmall : ∀ᶠ s in 𝓝 (0 : Fin F → ℝ), ∀ i, B s i < (t+1)*b i - A i c := by
      apply eventually_all.mpr
      intro i
      apply (hB i).continuousAt.eventually (gt_mem_nhds _)
      simp only [hzero]
      linarith [hc i]
    filter_upwards [hsmall] with s hs
    intro p hp
    have hpos : 0 < t + 1 := by linarith
    refine ⟨(t+1)⁻¹ • (p+c), ?_, ?_⟩
    · intro i
      rw [map_smul, smul_eq_mul, map_add, inv_mul_le_iff₀ hpos]
      linarith [hp i, hs i]
    · simp only [smul_inv_smul₀ hpos.ne', add_sub_cancel_right]
  -- A feasible p should be covered by a translate of the entire original Y.
  let G : Set ((Fin F → ℝ) × Point n) :=
    {z | z.2 ∈ poly A (B z.1) → ∃ y ∈ poly A b,
      ∀ i, A i z.2 - A i y + b i ≤ B z.1 i}
  have hlocal (p : Point n) : ((0 : Fin F → ℝ), p) ∈ interior G := by
    rw [mem_interior_iff_mem_nhds]
    have hleft (i : Fin F) : Continuous fun z : (Fin F → ℝ) × Point n => A i z.2 :=
      (hA i).comp continuous_snd
    have hright (i : Fin F) : Continuous fun z : (Fin F → ℝ) × Point n => B z.1 i :=
      (hB i).comp continuous_fst
    by_cases hp : ∀ i, A i p ≤ B 0 i
    · let y := t⁻¹ • p
      have he (i : Fin F) : A i p = t * A i y := by
        unfold y
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ ht0.ne']
      have hy : y ∈ poly A b := by
        intro i
        apply le_of_mul_le_mul_left _ ht0
        rw [← he, ← hzero]
        exact hp i
      -- Tight facets use feasibility, all others have strict slack at scale t.
      have hall : ∀ᶠ z in 𝓝 ((0 : Fin F → ℝ), p), ∀ i,
          A i z.2 ≤ B z.1 i → A i z.2 - A i y + b i ≤ B z.1 i := by
        apply eventually_all.mpr
        intro i
        rcases (hy i).eq_or_lt with hi | hi
        · exact Eventually.of_forall fun z hz => by linarith
        · have hlt : A i p - A i y + b i < B 0 i := by
            rw [hzero, he]
            nlinarith
          have hh := ((hleft i).sub (continuous_const (y := A i y)) |>.add (continuous_const (y := b i)))
          filter_upwards [(isOpen_lt hh (hright i)).mem_nhds (x := ((0 : Fin F → ℝ), p)) hlt]
            with z hz
          exact fun _ => le_of_lt hz
      filter_upwards [hall] with z hz
      exact fun h => ⟨y, hy, fun i => hz i (h i)⟩
    · push Not at hp
      obtain ⟨i, hi⟩ := hp
      filter_upwards [(isOpen_lt (hright i) (hleft i)).mem_nhds (x := ((0 : Fin F → ℝ), p)) hi] with z hz
      exact fun h => (not_le_of_gt hz (h i)).elim
  obtain ⟨u, v, hu, _, hu0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Fin F → ℝ))) hK (isOpen_interior (s := G))
    (by
      rintro ⟨s,p⟩ ⟨hs,_⟩
      change s = 0 at hs
      subst s
      exact hlocal p)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds (hu0 rfl)) hbound)
  refine ⟨ε, hε, ?_⟩
  intro s hs
  have hmem : s ∈ Metric.ball (0 : Fin F → ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (hs i).1]
    exact (hs i).2
  obtain ⟨hsu, hsub⟩ := hball hmem
  change decom (poly A (B s)) X
  unfold decom
  ext p
  constructor
  · intro hp
    have hg : (s,p) ∈ G := interior_subset (huv ⟨hsu, hv (hsub hp)⟩)
    obtain ⟨y, hy, hcover⟩ := hg hp
    unfold decom at hdec
    rw [hdec] at hy
    obtain ⟨x, hx, r, hr, hyx⟩ := hy
    refine ⟨x, hx, p - y + r, ?_, by rw [hyx]; abel⟩
    intro w hw i
    rw [add_assoc, map_add, map_sub]
    exact (add_le_add_right (hr w hw i) _).trans (hcover i)
  · rintro ⟨x, hx, r, hr, rfl⟩
    rw [add_comm]
    exact hr x hx
