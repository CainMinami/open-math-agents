import OMAStatements.S_mo_466014_c2

open OMA.S_mo_466014_c2 Set Filter
open scoped ContDiff Topology

private theorem obstruction : InverseRadiusObstruction := by
  intro n y u v hu hv
  rintro ⟨U, g, hU, h0, hd, hg, he⟩
  let f : ℝ → Coord n × ℝ × ℝ := fun t => (y, 2 * t ^ 2, 0)
  have hf : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have f0 : f 0 = (y, 0, 0) := by simp [f]
  have hcomp : DifferentiableAt ℝ (g ∘ f) 0 :=
    DifferentiableAt.comp 0 (by rw [f0]; exact hd) hf
  apply not_differentiableAt_abs_zero
  apply (hcomp.const_mul (Real.sqrt 2)).congr_of_eventuallyEq
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U :=
    hf.continuousAt.eventually (hU.eventually_mem (by rw [f0]; exact h0))
  have small (w : ℝ) (hw : 0 < w) : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < w :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by simpa using hw))
  filter_upwards [hmem, small u hu, small v hv] with t ht htu htv
  change |t| = Real.sqrt 2 * g (f t)
  by_cases h : t = 0
  · simp [h, f0, hg]
  have hp := abs_pos.mpr h
  have eq : f t = rounded y |t| |t| := by simp [rounded, f, ← sq]
  rw [eq] at ht ⊢
  rw [he _ ⟨hp, htu⟩ _ ⟨hp, htv⟩ ht, ← two_mul, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hp.le]
  have hs : 0 < Real.sqrt 2 := by positivity
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_466014_c2.main := by
  refine ⟨?_, obstruction⟩
  intro X Y B C r s hr pr hs ps
  refine ⟨fun p => 2 * (r p.1 * s p.2), fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [hr, hs]
  · intro p hx hy
    exact mul_pos (by norm_num) (mul_pos (pr _ hx) (ps _ hy))
  · intro n S z c a b hz hc ha hb da db hreg
    refine ⟨fun w => 2 * (a w * b w), ?_, contDiffAt_const.mul (ha.mul hb), ?_⟩
    · intro w hw
      simp only [(hc w hw).1, (hc w hw).2]
    intro h
    have ha' := ha.differentiableAt (by simp)
    have hb' := hb.differentiableAt (by simp)
    have hab : DifferentiableAt ℝ (fun w => a w * b w) z := ha'.mul hb'
    rw [fderiv_const_mul hab, fderiv_fun_mul ha' hb']
    apply smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    simp only [(hc z hz).1, (hc z hz).2, mul_eq_zero] at h
    rcases h with h | h | h
    · norm_num at h
    · have hn := hreg.resolve_left (not_not.mpr h)
      rw [h, zero_smul, zero_add]
      exact smul_ne_zero hn (da h)
    · have hn := hreg.resolve_right (not_not.mpr h)
      rw [h, zero_smul, add_zero]
      exact smul_ne_zero hn (db h)
  · intro n V u v c _ _ _ hc
    refine ⟨fun p => p.2.1, by fun_prop, ?_, ?_⟩
    · intro p h
      rw [fderiv.fst differentiableAt_snd, fderiv_snd] at h
      have he := DFunLike.congr_fun h ((0 : Coord n), (1 : ℝ), (0 : ℝ))
      exact one_ne_zero (show (1 : ℝ) = 0 from he)
    · intro y hy a ha b hb
      simp only [rounded, (hc y hy a ha b hb).1, (hc y hy a ha b hb).2]
