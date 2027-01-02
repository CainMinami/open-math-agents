import OMAStatements.S_mo_486723_c2

open OMA.S_mo_486723_c2 Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_486723_c2.main := by
  intro n _ T K X ν H h
  rintro ⟨η, F, hη, _, _, _, _, matchVel⟩
  have hK := h.body 0 ⟨le_rfl, h.positive⟩
  obtain ⟨L, hL⟩ := hη.exists_lipschitzOnWith (by simp) hK.2.1 hK.1
  obtain ⟨x, hx, y, hy, hne⟩ := hK.2.2.2.1
  have front (s : ℝ) (hs : s ∈ Ico 0 T) (z : E n) (hz : z ∈ frontier (K 0)) :
      X s z ∈ frontier (K s) := by
    rw [← h.surface s hs]
    exact mem_image_of_mem _ hz
  have mem (s : ℝ) (hs : s ∈ Ico 0 T) (z : E n) (hz : z ∈ frontier (K 0)) :
      X s z ∈ K 0 :=
    h.inside s hs ((h.body s hs).1.isClosed.frontier_subset (front s hs z hz))
  have ode (s : ℝ) (hs : s ∈ Ioo 0 T) (z : E n) (hz : z ∈ frontier (K 0)) :
      HasDerivAt (fun u => X u z) (η (X s z)) s := by
    rw [matchVel s hs _ (front s ⟨hs.1.le, hs.2⟩ z hz)]
    exact h.motion s hs z hz
  -- Run both boundary trajectories backwards from t to zero.
  have estimate (t : ℝ) (ht : t ∈ Ioo 0 T) :
      dist x y ≤ dist (X t x) (X t y) * Real.exp (L * t) := by
    have rev (u : ℝ) (hu : u ∈ Ico 0 t) : t - u ∈ Ioo 0 T :=
      ⟨sub_pos.mpr hu.2, lt_of_le_of_lt (sub_le_self _ hu.1) ht.2⟩
    have cont (z : E n) (hz : z ∈ frontier (K 0)) :
        ContinuousOn (fun u => X (t - u) z) (Icc 0 t) := by
      intro u hu
      have hs : t - u ∈ Ico 0 T :=
        ⟨sub_nonneg.mpr hu.2, lt_of_le_of_lt (sub_le_self _ hu.1) ht.2⟩
      have hc : ContinuousAt (fun v : ℝ => (t - v, z)) u := by fun_prop
      apply ContinuousAt.continuousWithinAt
      exact (h.smooth _ hs z hz).continuousAt.tendsto.comp hc.tendsto
    have back (z : E n) (hz : z ∈ frontier (K 0)) (u : ℝ) (hu : u ∈ Ico 0 t) :
        HasDerivWithinAt (fun v => X (t - v) z) (-η (X (t - u) z)) (Ici u) u :=
      ((ode _ (rev u hu) z hz).comp_const_sub t u).hasDerivWithinAt
    have stays (z : E n) (hz : z ∈ frontier (K 0)) (u : ℝ) (hu : u ∈ Ico 0 t) :
        X (t - u) z ∈ K 0 :=
      mem _ ⟨(rev u hu).1.le, (rev u hu).2⟩ z hz
    have lip : LipschitzOnWith L (fun p => -η p) (K 0) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      simpa only [dist_neg_neg] using hL.dist_le_mul a ha b hb
    have bound := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ p => -η p) (s := fun _ => K 0)
      (fun _ _ => lip) (cont x hx) (back x hx) (stays x hx)
      (cont y hy) (back y hy) (stays y hy) le_rfl t ⟨ht.1.le, le_rfl⟩
    simpa only [sub_self, sub_zero, h.initial x hx, h.initial y hy] using bound
  obtain ⟨p, hp⟩ := h.extinction
  have lim := ((hp x hx).dist (hp y hy)).mul
    ((tendsto_const_nhds (x := (L : ℝ))).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] T) (𝓝 T))).rexp
  have hz := ge_of_tendsto lim (show ∀ᶠ t in 𝓝[<] T,
      dist x y ≤ dist (X t x) (X t y) * Real.exp (L * t) from
    eventually_of_mem (Ioo_mem_nhdsLT h.positive) estimate)
  simp only [dist_self, zero_mul] at hz
  exact hne (dist_le_zero.mp hz)
