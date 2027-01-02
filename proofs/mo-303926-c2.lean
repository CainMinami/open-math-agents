import OMAStatements.S_mo_303926_c2
open OMA.S_mo_303926_c2 MeasureTheory Filter
open scoped Topology Real
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem recover (x : C(PeriodCircle, ℝ)) : value (coeff x) = signal x := by
  let μ := @AddCircle.haarAddCircle (2 * π) _
  let F : C(PeriodCircle, ℂ) := ⟨fun t => (x t : ℂ), by fun_prop⟩
  have hs := hasSum_fourier_series_L2 (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F)
  simp_rw [fourierCoeff_toLp] at hs
  have he : synthesis (coeff x) = ContinuousMap.toLp 2 μ ℂ F := hs.tsum_eq
  funext t
  let L := 𝓝 (t : PeriodCircle) ⊓ ae μ
  have : L.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s h u hu
    by_contra hn
    have sub : s ⊆ uᶜ := fun y hy hyu => hn ⟨y, hy, hyu⟩
    exact (μ.measure_pos_of_mem_nhds h).ne' (measure_mono_null sub (mem_ae_iff.mp hu))
  have hae : (⇑(synthesis (coeff x))) =ᶠ[L] ⇑F := by
    rw [he]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F).filter_mono inf_le_right
  have ht : Tendsto (synthesis (coeff x)) L (𝓝 (F t)) :=
    (F.continuous.continuousAt.tendsto.mono_left inf_le_left).congr' hae.symm
  exact congrArg Complex.re ht.limUnder_eq

/-- Maximize the exponentially weighted coordinate over a period starting at a zero.
The positive maximum lies in the interior and has the requested phase slope. -/
private theorem oblique (x : C(PeriodCircle, ℝ)) (hd : Differentiable ℝ (signal x))
    (z : ℝ) (hz : signal x z = 0) (a b : ℝ) (ha : a ≠ 0)
    (hp : ∃ t, 0 < signal x t / a) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ t, signal x t = r * a ∧ deriv (signal x) t = r * b := by
  let f := signal x
  let m := b / a
  let g := fun t => f t / a * Real.exp (-m * t)
  have hg (t : ℝ) : HasDerivAt g
      (deriv f t / a * Real.exp (-m * t) + f t / a * (Real.exp (-m * t) * -m)) t := by
    simpa only [mul_one] using! ((hd t).hasDerivAt.div_const a).mul
      (((hasDerivAt_id' t).const_mul (-m)).exp)
  obtain ⟨u, hu⟩ := hp
  have hmem : (u : PeriodCircle) ∈ ((↑) : ℝ → PeriodCircle) '' Set.Icc z (z + 2 * π) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ _
  obtain ⟨v, hv, he⟩ := hmem
  have hvp : 0 < g v := by
    apply mul_pos _ (Real.exp_pos _)
    simpa only [f, signal, he] using hu
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨v, hv⟩
    (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn
  have hpos := hvp.trans_le (hmax hv)
  have hleft : g z = 0 := by simp [g, f, hz]
  have hright : g (z + 2 * π) = 0 := by
    simp only [g, f, signal, AddCircle.coe_add_period]
    change signal x z / a * _ = _
    rw [hz, zero_div, zero_mul]
  have hi : t ∈ Set.Ioo z (z + 2 * π) :=
    ⟨ht.1.lt_of_ne (fun e => (ne_of_lt hpos) (hleft.symm.trans (congrArg g e))),
     ht.2.lt_of_ne (fun e => (ne_of_gt hpos) ((congrArg g e).trans hright))⟩
  have hzero := (hmax.isLocalMax (Icc_mem_nhds hi.1 hi.2)).hasDerivAt_eq_zero (hg t)
  have eq : deriv f t / a = f t / a * m := by
    apply mul_right_cancel₀ (Real.exp_pos (-m * t)).ne'
    linarith
  refine ⟨f t / a, (pos_of_mul_pos_left hpos (Real.exp_pos _).le).le, t,
    (div_mul_cancel₀ _ ha).symm, ?_⟩
  change deriv f t = _
  rw [← div_mul_cancel₀ (deriv f t) ha, eq, mul_assoc, show m * a = b from div_mul_cancel₀ _ ha]

private theorem ray_unique {f : ℝ → ℝ} (h : starCurve f)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {t r : ℝ} (hr : 0 ≤ r)
    (h₁ : f t = r * a) (h₂ : deriv f t = r * b)
    {u : ℝ} (hu : f u = a) (hv : deriv f u = b) : r = 1 :=
  (h a b hab).unique ⟨hr, t, h₁, h₂⟩ ⟨zero_le_one, u, by simpa using hu, by simpa using hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_303926_c2.main := by
  intro x hd
  unfold criterion
  rw [recover]
  constructor
  · intro h
    by_cases hz : ∀ t, signal x t = 0
    · exact Or.inl hz
    right
    have hn (t : ℝ) (ht : signal x t = 0) : deriv (signal x) t ≠ 0 := by
      intro he
      apply hz
      intro u
      by_contra hu
      exact zero_ne_one (ray_unique h (Or.inl hu) (t := t) le_rfl
        (by simpa using ht) (by simpa using he) (u := u) rfl rfl)
    refine ⟨hn, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨r, ⟨hr, t, ht, he⟩, _⟩ := h a 0 (Or.inl ha)
      refine ⟨t, ?_⟩
      rw [ht, mul_div_cancel_right₀ _ ha]
      exact hr.lt_of_ne fun e => hn t (by rw [ht, ← e, zero_mul]) (by rw [he, mul_zero])
    · intro b hb
      obtain ⟨r, ⟨hr, t, ht, he⟩, _⟩ := h 0 b (Or.inr hb)
      rw [mul_zero] at ht
      refine ⟨t, ht, ?_⟩
      rw [he, mul_div_cancel_right₀ _ hb]
      exact hr.lt_of_ne fun e => hn t ht (by rw [he, ← e, zero_mul])
    · intro s t r hr h₁ h₂
      exact ray_unique h (or_iff_not_imp_left.mpr fun hnt => hn t (not_ne_iff.mp hnt))
        hr.le h₁ h₂ (u := t) rfl rfl
  · rintro (hz | ⟨hn, hp, hv, hu⟩) a b hab
    · have hf : signal x = fun _ => 0 := funext hz
      rw [hf]
      refine ⟨0, ⟨le_rfl, 0, by simp⟩, ?_⟩
      rintro r ⟨_, t, ht, he⟩
      simp only [deriv_const'] at he
      rcases hab with ha | hb
      · exact (mul_eq_zero.mp ht.symm).resolve_right ha
      · exact (mul_eq_zero.mp he.symm).resolve_right hb
    · have hex : ∃ r : ℝ, 0 ≤ r ∧ ∃ t, signal x t = r * a ∧ deriv (signal x) t = r * b := by
        by_cases ha : a = 0
        · subst a
          have hb := hab.resolve_left (not_not.mpr rfl)
          obtain ⟨t, ht, he⟩ := hv b hb
          exact ⟨_, he.le, t, by rw [mul_zero]; exact ht, (div_mul_cancel₀ _ hb).symm⟩
        obtain ⟨z, hz, _⟩ := hv 1 one_ne_zero
        exact oblique x hd z hz a b ha (hp a ha)
      obtain ⟨r, hr, t, ht, he⟩ := hex
      refine ⟨r, ⟨hr, t, ht, he⟩, ?_⟩
      rintro q ⟨hq, s, hs, hd'⟩
      have rp := hr.lt_of_ne fun e => hn t (ht.trans (by rw [← e, zero_mul]))
        (he.trans (by rw [← e, zero_mul]))
      have qp := hq.lt_of_ne fun e => hn s (hs.trans (by rw [← e, zero_mul]))
        (hd'.trans (by rw [← e, zero_mul]))
      apply (div_eq_one_iff_eq rp.ne').mp
      apply hu s t _ (div_pos qp rp)
      · change signal x s = _ * signal x t
        rw [hs, ht, ← mul_assoc, div_mul_cancel₀ _ rp.ne']
      · change deriv (signal x) s = _ * deriv (signal x) t
        rw [hd', he, ← mul_assoc, div_mul_cancel₀ _ rp.ne']
