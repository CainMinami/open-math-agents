import OMAStatements.S_mo_365521_c2

open Set OMA.S_mo_365521_c2

private theorem criterion {M : Type} [MetricSpace M] {a b c : M} {m : Bool}
    {L : ℝ} {γ : ℝ → M} (h : Route m c a L γ) :
    StrictMonoOn (fun t => dist b (γ t)) (Icc 0 L) ↔ LocalTest b L γ := by
  obtain ⟨_, _, _, hc, _, hg⟩ := h
  constructor
  · intro H
    constructor
    · intro t ht ε he
      have ht' : t ∈ Icc 0 L := ⟨ht.1, ht.2.le⟩
      obtain ⟨r, hr, hd⟩ := hg t ht'
      refine ⟨min r ε, lt_min hr he, ?_⟩
      intro u hu hδ
      have hu' : u ∈ Icc 0 L := ⟨ht.1.trans hu.1.le, hu.2⟩
      have hp := sub_pos.mpr hu.1
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
      rw [hd t ht' u hu' (by simpa using hr) (by rwa [abs_of_pos hp]), abs_of_pos hp]
      have hlt : dist b (γ t) < dist b (γ u) := H ht' hu' hu.1
      nlinarith [sq_lt_sq' (by linarith [dist_nonneg (x := b) (y := γ t)] :
        -dist b (γ u) < dist b (γ t)) hlt, mul_pos (sub_pos.mpr h₂) hp]
    · rintro ⟨s, u, R, hs, hsu, hu, hR⟩
      exact (H ⟨hs, hsu.le.trans hu⟩ ⟨hs.trans hsu.le, hu⟩ hsu).ne
        ((hR s (left_mem_Icc.mpr hsu.le)).trans (hR u (right_mem_Icc.mpr hsu.le)).symm)
  rintro ⟨test, sphere⟩
  let f := fun t => dist b (γ t) ^ 2
  have cf : ContinuousOn f (Icc 0 L) := ((continuous_const.dist continuous_id : Continuous (fun z : M => dist b z)).comp_continuousOn hc).pow 2
  have mono : MonotoneOn (fun t => dist b (γ t)) (Icc 0 L) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    by_contra! bad
    change dist b (γ y) < dist b (γ x) at bad
    have drop : f y < f x := by
      dsimp [f]
      nlinarith [dist_nonneg (x := b) (y := γ y)]
    -- A small positive tilt forces a maximum strictly before y.
    let k := (f x - f y) / (2 * (y - x))
    have hk : 0 < k := div_pos (sub_pos.mpr drop) (by linarith)
    have ke : k * (2 * (y - x)) = f x - f y :=
      div_mul_cancel₀ _ (by linarith)
    have sub : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx.1 hy.2
    have cg : ContinuousOn (fun t => f t + k * t) (Icc x y) :=
      (cf.mono sub).add (continuousOn_const.mul continuousOn_id)
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) cg
    have ty : t < y := by
      apply lt_of_le_of_ne ht.2
      rintro rfl
      have hm : f x + k * x ≤ f t + k * t := hmax (left_mem_Icc.mpr hxy.le)
      linarith
    obtain ⟨δ, hδ, bound⟩ := test t ⟨(sub ht).1, ty.trans_le hy.2⟩ (k / 2) (by linarith)
    obtain ⟨u, tu, hu⟩ := exists_between (lt_min ty (show t < t + δ by linarith))
    obtain ⟨uy, ud⟩ := lt_min_iff.mp hu
    have hm : f u + k * u ≤ f t + k * t := hmax
      (show u ∈ Icc x y from ⟨ht.1.trans tu.le, uy.le⟩)
    have hb : f t + dist (γ t) (γ u) ^ 2 - f u ≤ k / 2 * (u - t) :=
      bound u ⟨tu, uy.le.trans hy.2⟩ (by linarith)
    nlinarith [sq_nonneg (dist (γ t) (γ u)), mul_pos hk (sub_pos.mpr tu)]
  intro x hx y hy hxy
  refine lt_of_le_of_ne (mono hx hy hxy.le) ?_
  intro he
  apply sphere
  refine ⟨x, y, dist b (γ x), hx.1, hxy, hy.2, ?_⟩
  intro t ht
  have ht' := Icc_subset_Icc hx.1 hy.2 ht
  exact le_antisymm ((mono ht' hy ht.2).trans he.ge) (mono hx ht' ht.1)

theorem OMA.solution : type_of% @OMA.S_mo_365521_c2.main := by
  intro E _ _ _ M _ _ _ _ _ _ a b m e
  ext c
  constructor
  · rintro ⟨⟨L, γ, h, p⟩, all⟩
    exact ⟨⟨L, γ, h, (criterion h).mp p⟩, fun he l g r => (criterion r).mp (all he l g r)⟩
  · rintro ⟨⟨L, γ, h, p⟩, all⟩
    exact ⟨⟨L, γ, h, (criterion h).mpr p⟩, fun he l g r => (criterion r).mpr (all he l g r)⟩
