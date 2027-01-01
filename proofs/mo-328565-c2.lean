import OMAStatements.S_mo_328565_c2

open OMA.S_mo_328565_c2 OMA.S_mo_328565_c2.Beam Set Filter MeasureTheory
open scoped Topology

private theorem energyDerivative (u : Beam) (hr : u.Regular)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc 0 u.L) :
    HasDerivAt (fun s => u.density s x) (u.rate t x) t := by
  obtain ⟨p, v, w, a, c⟩ := (hr.2 t ht).2.2.2 x hx
  have hs := (p.2.2.2.2.add v.1).add (w.1.const_mul u.l)
  have hn := w.2.2.2.2.sub (p.1.const_mul u.l)
  have hkin := (((p.2.1.pow 2).const_mul u.ρ₁).add
    ((v.2.1.pow 2).const_mul u.ρ₂)).add ((w.2.1.pow 2).const_mul u.ρ₁)
  have hmech := ((hkin.add ((v.2.2.2.2.pow 2).const_mul u.b)).add
    ((hs.pow 2).const_mul u.k)).add ((hn.pow 2).const_mul u.k₀)
  convert ((hmech.add (a.1.pow 2)).add (c.1.pow 2)).div_const 2 using 1
  all_goals first | rfl | (dsimp only [rate, shear, shearRate, axial, axialRate, Pi.add_apply, Pi.sub_apply]; ring)

private theorem balance (u : Beam) (hr : u.Regular) (he : u.System)
    {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 u.L) :
    HasDerivAt (u.flux t) (u.rate t x + u.loss t x) x := by
  obtain ⟨p, v, w, a, c⟩ := (hr.2 t ht).2.2.2 x (mem_Icc_of_Ioo hx)
  obtain ⟨hq, hm, hn, ha, hc⟩ := he t ht x hx
  have h := ((hq.mul p.2.2.2.1).add (hm.mul v.2.2.2.1)).add (hn.mul w.2.2.2.1)
  convert (h.add (ha.mul a.2)).add (hc.mul c.2) using 1
  all_goals first | rfl | (dsimp only [rate, loss, Q, M, N, shearRate, axialRate]; ring)

private theorem endFlux (u : Beam) (hb : u.Boundary)
    {t x : ℝ} (ht : 0 < t) (hx : x = 0 ∨ x = u.L) : u.flux t x = 0 := by
  have fixed (f : Field) (h : ∀ s > 0, f s x = 0) : T f t x = 0 := by
    have d : HasDerivAt (fun s => f s x) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds ht).mono fun s hs => h s hs)
    exact d.deriv
  have p := fixed u.φ fun s hs => (hb s hs x hx).1
  have v := fixed u.ψ fun s hs => (hb s hs x hx).2.1
  have w := fixed u.ω fun s hs => (hb s hs x hx).2.2.1
  obtain ⟨_, _, _, a, c⟩ := hb t ht x hx
  simp [flux, p, v, w, a, c]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_328565_c2.main := by
  intro u hp hr he hb t ht
  have hL := hp.1.le
  have hrate : ContinuousOn (u.rate t) (Icc 0 u.L) :=
    hr.1.comp (f := fun x : ℝ => (t, x)) (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
  obtain ⟨hd, hf, hl, _⟩ := hr.2 t ht
  have int {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 u.L)) :
      IntervalIntegrable f volume 0 u.L :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hL])
  have meas {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 u.L)) :
      AEStronglyMeasurable f (volume.restrict (uIoc 0 u.L)) := by
    rw [uIoc_of_le hL]
    exact (h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun x => u.rate t x + u.loss t x) hL hf
    (fun _ hx => balance u hr he ht hx) ((int hrate).add (int hl))
  rw [intervalIntegral.integral_add (int hrate) (int hl),
    endFlux u hb ht (Or.inr rfl), endFlux u hb ht (Or.inl rfl), sub_zero] at hsum
  constructor
  · rw [← eq_neg_of_add_eq_zero_left hsum]
    have pos : ∀ s ∈ Icc (t / 2) (t + 1), 0 < s :=
      fun _ hs => lt_of_lt_of_le (by positivity) hs.1
    have hc : ContinuousOn (Function.uncurry u.rate) (Icc (t / 2) (t + 1) ×ˢ Icc 0 u.L) :=
      hr.1.mono fun z hz => ⟨pos z.1 hz.1, hz.2⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    have hn : Icc (t / 2) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := u.density) (F' := u.rate) (bound := fun _ => B) hn
      (Eventually.mono (eventually_mem_set.mpr hn) fun s hs => meas (hr.2 s (pos s hs)).1)
      (int hd) (meas hrate) _ intervalIntegrable_const _).2
    · filter_upwards with x hx s hs
      rw [uIoc_of_le hL] at hx
      exact hB (s, x) ⟨hs, hx.1.le, hx.2⟩
    · filter_upwards with x hx s hs
      rw [uIoc_of_le hL] at hx
      exact energyDerivative u hr (pos s hs) ⟨hx.1.le, hx.2⟩
  · apply neg_nonpos.mpr
    apply intervalIntegral.integral_nonneg hL
    intro x _
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h0⟩ := hp
    unfold loss
    positivity
