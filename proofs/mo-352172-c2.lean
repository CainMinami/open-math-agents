import OMAStatements.S_mo_352172_c2

open MeasureTheory Filter Polynomial Real
open scoped NNReal
open OMA.S_mo_352172_c2

namespace Counterexample

private lemma zero_local {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsLocalMG F P (fun _ _ => 0) := by
  refine ⟨fun _ => stronglyMeasurable_const, fun n _ => n, ?_,
    fun n => isStoppingTime_const F (n : ℝ≥0),
    Eventually.of_forall fun _ => tendsto_natCast_atTop_atTop,
    fun _ => martingale_zero ℝ F P⟩
  intro i j hij ω
  exact Nat.cast_le.mpr hij

private lemma sine_diffusion {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsDiffusion F P (fun _ s => cos s) (fun _ _ => 0) (fun t _ => sin t) := by
  refine ⟨continuous_cos.measurable.comp measurable_snd, measurable_const,
    fun _ => stronglyMeasurable_const, Eventually.of_forall fun ω =>
      ⟨continuous_sin.comp NNReal.continuous_coe, fun t =>
        ⟨continuous_cos.intervalIntegrable _ _, continuous_const.intervalIntegrable _ _⟩⟩,
    ?_, ?_⟩
  all_goals simp [integral_cos, zero_local]

private lemma specialize (p : Polynomial (Polynomial ℝ)) (t x : ℝ) :
    (slice p t).eval x = (p.eval (C x)).eval t := by
  simpa [slice] using eval_map_apply (p := p) (f := evalRingHom t) (C x)

/-- Each height in (0,1) is visited infinitely often. First freeze the
height, then freeze time, using polynomial uniqueness in each variable. -/
private lemma constant_slices (p : Polynomial (Polynomial ℝ)) (c : ℝ)
    (h : ∀ t : ℝ≥0, (slice p t).eval (sin t) = c) (t : ℝ) :
    slice p t = C c := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono ?_
  intro x hx
  let u : ℕ → ℝ := fun n => arcsin x + n * (2 * π)
  have hu : Function.Injective u := by
    intro i j hij
    have e := mul_right_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity)
      (add_left_cancel (show arcsin x + i * (2 * π) = arcsin x + j * (2 * π) from hij))
    exact_mod_cast e
  have he : p.eval (C x) = C c := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hu).mono ?_
    rintro _ ⟨n, rfl⟩
    have hn : 0 ≤ u n := add_nonneg (arcsin_nonneg.mpr hx.1.le) (by positivity)
    have hs : sin (u n) = x := by
      unfold u
      rw [sin_add_nat_mul_two_pi, sin_arcsin (by linarith [hx.1]) hx.2.le]
    change (p.eval (C x)).eval (u n) = (C c).eval (u n)
    rw [eval_C, ← specialize, ← hs]
    exact h ⟨u n, hn⟩
  change (slice p t).eval x = (C c).eval x
  rw [specialize, he, eval_C, eval_C]

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352172_c2.main) := by
  intro hall
  let P : Measure Unit := Measure.dirac ()
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊥
  obtain ⟨p, hp⟩ := hall Unit P F _ _ _ (Counterexample.sine_diffusion F P)
  obtain ⟨_, ⟨t, ht⟩, hm⟩ := hp 1
  have hc : ∀ s : ℝ≥0, (slice (p 1) s).eval (sin s) = (slice (p 1) 0).eval 0 := by
    intro s
    have he := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ s from bot_le)
      (s := Set.univ) MeasurableSet.univ
    simpa [P] using he.symm
  rw [Counterexample.constant_slices _ _ hc, natDegree_C] at ht
  contradiction
