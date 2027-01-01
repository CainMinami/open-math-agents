import OMAStatements.S_mo_395759_c2

open Set Filter OMA.S_mo_395759_c2
open scoped ContDiff

/- A positive vertical coordinate of the centre would force the
continuous graph to pass through a forbidden height near zero. -/
private theorem arc_bound {g : ℝ → ℝ} (hg : CircularArc (-1) 1 g) :
    ∀ x ∈ Icc (-1 : ℝ) 1, g x ≤ 1 := by
  obtain ⟨hc, ha, hb, _, h, k, r, _, he⟩ := hg
  have hl := he (-1) (by constructor <;> norm_num)
  have hr := he 1 (by constructor <;> norm_num)
  rw [ha] at hl
  rw [hb] at hr
  have hh : h = 0 := by nlinarith
  subst h
  intro x hx
  by_contra! hxg
  have hk : 0 < k := by
    by_contra! hn
    nlinarith [he x hx, sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ g x by linarith) hn]
  have hi : Icc (-1 : ℝ) x ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  obtain ⟨y, hy, hyk⟩ := intermediate_value_Icc hx.1 (hc.mono hi)
    (show min k 1 ∈ Icc (g (-1)) (g x) from
      ⟨by rw [ha]; exact le_min hk.le zero_le_one, (min_le_right _ _).trans hxg.le⟩)
  have eq := he y (hi hy)
  rw [hyk] at eq
  have hy' := hi hy
  have hsq : y^2 ≤ 1 := by nlinarith [hy'.1, hy'.2]
  rcases le_total k 1 with h | h
  · rw [min_eq_left h] at eq
    nlinarith
  · rw [min_eq_right h] at eq
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395759_c2.main) := by
  intro H
  obtain ⟨C, hC⟩ := H (-1) 1 (by norm_num)
  let u : ℝ → ℝ := fun x => 3 - 3 * x^2
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  obtain ⟨f, _, ht, _, g, hg, hlim⟩ := hC u hu (by norm_num [u]) (by norm_num [u])
    (by intro x hx; dsimp [u]; nlinarith [hx.1, hx.2])
  have mass : (∫ x in (-1 : ℝ)..1, u x) = 4 := by
    unfold u
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  obtain ⟨t, ht0, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  obtain ⟨hf, _, _, _, hm⟩ := ht t ht0
  rw [mass] at hm
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have fi := hf.intervalIntegrable_of_Icc hab (μ := MeasureTheory.volume)
  have gi := hg.1.intervalIntegrable_of_Icc hab (μ := MeasureTheory.volume)
  have hle := intervalIntegral.integral_mono_on hab (fi.sub (intervalIntegrable_const
    (c := (1 : ℝ)))) (fi.sub gi).abs (fun x hx =>
      (sub_le_sub_left (arc_bound hg x hx) (f t x)).trans (le_abs_self _))
  rw [intervalIntegral.integral_sub fi (intervalIntegrable_const),
    intervalIntegral.integral_const, hm] at hle
  norm_num at hle
  change (∫ x in (-1 : ℝ)..1, |f t x - g x|) < 1 at hsmall
  linarith
