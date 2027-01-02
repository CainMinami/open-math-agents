import OMAStatements.S_mo_423923_c2
open Real Set Filter MeasureTheory OMA.S_mo_423923_c2
open scoped Topology ContDiff

noncomputable section
namespace Counter

def w (x : ℝ) := x * exp (-x)
def a (t : ℝ) := exp (-t / 2)
def U (p : ℝ × ℝ) := a p.1 * w p.2
def V (p : ℝ × ℝ) := a p.1 * cos (p.2 - p.1)

lemma wi : IntegrableOn w (Ioi 0) := by
  unfold w; simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1)
    (by norm_num) (by norm_num)

lemma weighted {h : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn h (Ici 0))
    (hb : ∀ x ∈ Ici (0 : ℝ), |h x| ≤ C) :
    IntegrableOn (fun x => h x * w x) (Ioi 0) := by
  apply Integrable.bdd_mul (c := C) wi ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (Real.norm_eq_abs _).trans_le (hb x (Ioi_subset_Ici_self hx))

def L (d dd : ℝ → ℝ) (x : ℝ) := (-1 : ℝ) * d x + 1^2 / 2 * dd x

lemma spatial {φ d dd : ℝ → ℝ} (h : Test φ d dd) :
    IntegrableOn (fun x => L d dd x * w x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), L d dd x * w x) =
      -(∫ x in Ioi (0 : ℝ), φ x * w x) / 2 := by
  obtain ⟨hz, hc, hd, C, hb⟩ := h
  have cp : ContinuousOn φ (Ici 0) := fun x hx => (hd x hx).1.continuousWithinAt
  have cd : ContinuousOn d (Ici 0) := fun x hx => (hd x hx).2.continuousWithinAt
  have hi : IntegrableOn (fun x => L d dd x * w x) (Ioi 0) := by
    apply weighted (C := C + C / 2)
    · unfold L
      exact (continuousOn_const.mul cd).add (continuousOn_const.mul hc)
    intro x hx
    unfold L
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul, one_pow, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [(hb x hx).2.1, (hb x hx).2.2]
  refine ⟨hi, ?_⟩
  have hj := weighted cp (C := C) (fun x hx => (hb x hx).1)
  let F := fun x => (w x * d x - (w x + exp (-x)) * φ x) / 2
  have cf : ContinuousWithinAt F (Ici 0) 0 := by
    have cw : Continuous w := by unfold w; fun_prop
    exact (((cw.continuousWithinAt.mul (cd 0 (mem_Ici.mpr le_rfl))).sub
      ((cw.add (by fun_prop : Continuous (fun x : ℝ => exp (-x)))).continuousWithinAt.mul
        (cp 0 (mem_Ici.mpr le_rfl)))).div_const 2)
  have df : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (L d dd x * w x + (1/2 : ℝ) * (φ x * w x)) x := by
    intro x hx
    have hp := (hd x (Ioi_subset_Ici_self hx)).1.hasDerivAt (Ici_mem_nhds (mem_Ioi.mp hx))
    have hd' := (hd x (Ioi_subset_Ici_self hx)).2.hasDerivAt (Ici_mem_nhds (mem_Ioi.mp hx))
    have he := (hasDerivAt_id' x).neg.exp
    have hw := (hasDerivAt_id' x).mul he
    convert (((hw.mul hd').sub ((hw.add he).mul hp)).div_const 2) using 1
    <;> first | rfl | (simp only [L,w,Pi.neg_apply,Pi.mul_apply,Pi.add_apply]; ring)
  have lim : Tendsto F atTop (𝓝 0) := by
    have hw : Tendsto w atTop (𝓝 0) := by unfold w; simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hs : Tendsto (fun x => w x + exp (-x)) atTop (𝓝 0) := by simpa using hw.add he
    have bd : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ d) := by
      refine ⟨C, ?_⟩
      change ∀ᶠ x in atTop, ‖d x‖ ≤ C
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (Real.norm_eq_abs _).trans_le (hb x (mem_Ici.mpr hx)).2.1
    have bp : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ φ) := by
      refine ⟨C, ?_⟩
      change ∀ᶠ x in atTop, ‖φ x‖ ≤ C
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (Real.norm_eq_abs _).trans_le (hb x (mem_Ici.mpr hx)).1
    simpa [F] using ((hw.zero_mul_isBoundedUnder_le bd).sub
      (hs.zero_mul_isBoundedUnder_le bp)).div_const 2
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto cf df
    (Integrable.add hi (Integrable.const_mul hj (1/2 : ℝ))) lim
  rw [integral_add hi (Integrable.const_mul hj (1/2 : ℝ)), integral_const_mul] at eq
  simp [F, hz, show w 0 = 0 by simp [w]] at eq
  linarith

lemma da (t : ℝ) : HasDerivAt a (-a t / 2) t := by
  convert ((hasDerivAt_id' t).neg.div_const 2).exp using 1
  <;> first | rfl | (simp only [a,Pi.neg_apply]; ring)

lemma weakU : Weak (fun _ => -1) (fun _ => 1) U w := by
  refine ⟨by unfold U a w; fun_prop, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨by simp [U,w], fun x hx => ?_, Integrable.const_mul wi (a t)⟩
    simp only [U, a, w]
    positivity
  · intro x _
    simp [U,a]
  intro φ d dd test t _
  obtain ⟨hi, eq⟩ := spatial test
  let M := ∫ x in Ioi (0 : ℝ), φ x * w x
  have rearr : ∀ s x : ℝ, L d dd x * U (s,x) = a s * (L d dd x * w x) := by
    intros; unfold U; ring
  have key : (fun s : ℝ => ∫ x in Ioi (0 : ℝ), L d dd x * U (s,x)) =
      fun s => a s * (-M / 2) := by
    funext s
    simp_rw [rearr, integral_const_mul, eq, M]
  change (∀ s ∈ Icc 0 t, IntegrableOn (fun x => L d dd x * U (s,x)) (Ioi 0)) ∧
    IntervalIntegrable (fun s => ∫ x in Ioi (0 : ℝ), L d dd x * U (s,x)) volume 0 t ∧
    _ = ∫ s in (0 : ℝ)..t, ∫ x in Ioi (0 : ℝ), L d dd x * U (s,x)
  rw [key]
  have it : IntervalIntegrable (fun s => a s * (-M / 2)) volume 0 t :=
    Continuous.intervalIntegrable (by unfold a; fun_prop) _ _
  refine ⟨?_, it, ?_⟩
  · intro s _
    simp_rw [rearr]
    exact Integrable.const_mul hi _
  have diff : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => a r * M) (a s * (-M / 2)) s := by
    intro s _
    convert (da s).mul_const M using 1
    <;> first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt diff it]
  have fac : ∀ x, φ x * (U (t,x) - w x) = (a t - 1) * (φ x * w x) := by
    intro x; unfold U; ring
  simp_rw [fac, integral_const_mul]
  change (a t - 1) * M = _
  rw [show a 0 = 1 by simp [a]]
  ring

lemma cosZero : (∫ x in Ioi (0 : ℝ), cos x * w x) = 0 := by
  have test : Test sin cos (fun x => -sin x) := by
    refine ⟨sin_zero, by fun_prop, fun x _ => ⟨(hasDerivAt_sin x).hasDerivWithinAt,
      (hasDerivAt_cos x).hasDerivWithinAt⟩, 1, fun x _ => ?_⟩
    exact ⟨abs_sin_le_one x, abs_cos_le_one x, by simpa using abs_sin_le_one x⟩
  have eq := (spatial test).2
  have hi := weighted (C := 1) continuous_cos.continuousOn (fun x _ => abs_cos_le_one x)
  have hj := weighted (C := 1) continuous_sin.continuousOn (fun x _ => abs_sin_le_one x)
  have fac : ∀ x, L cos (fun y => -sin y) x * w x =
      -(cos x * w x) + (-1/2 : ℝ) * (sin x * w x) := by
    intro x; unfold L; ring
  simp_rw [fac] at eq
  rw [integral_add (show IntegrableOn (fun x => -(cos x * w x)) (Ioi 0) volume from Integrable.neg hi) (Integrable.const_mul hj _),
    integral_neg, integral_const_mul] at eq
  linarith

lemma pde (t x : ℝ) :
    deriv (fun s => V (s,x)) t - (-1) * deriv (fun y => V (t,y)) x -
      (1 : ℝ)^2 / 2 * deriv (deriv (fun y => V (t,y))) x = 0 := by
  have ht := (da t).mul (((hasDerivAt_id' t).const_sub x).cos)
  have hx : deriv (fun y => V (t,y)) = fun y => a t * -sin (y-t) := by
    funext y
    simp [V]
  have hxx := (((hasDerivAt_id' x).sub_const t).sin.neg.const_mul (a t)).deriv
  erw [hx, hxx]
  unfold V
  erw [ht.deriv]
  ring

lemma boundary (hi : IntervalIntegrable (fun t => a t * V (t,0) / 2) volume 0 π) :
    0 < ∫ t in (0 : ℝ)..π, a t * V (t,0) / 2 := by
  let B := fun t => a t * a t * (sin t - cos t) / 4
  have db : ∀ t ∈ uIcc 0 π, HasDerivAt B (a t * V (t,0) / 2) t := by
    intro t _
    convert (((da t).mul (da t)).mul ((hasDerivAt_sin t).sub (hasDerivAt_cos t))).div_const 4 using 1
    <;> first | rfl | (simp [V,Pi.mul_apply,Pi.sub_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt db hi]
  simp [B, a]
  nlinarith [sq_nonneg (exp (-π / 2))]

lemma bdConst (c : ℝ) : BD (fun _ => c) := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨‖c‖, fun p => (norm_iteratedFDeriv_zero).le⟩
  exact ⟨0, fun p => by rw [iteratedFDeriv_const_of_ne hn]; simp⟩

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423923_c2.main) := by
  intro h
  have hi := weighted (C := 1) continuous_cos.continuousOn (fun x _ => abs_cos_le_one x)
  have hf : ∀ x, U (π,x) * V (π,x) = (-(a π * a π)) * (cos x * w x) := by
    intro x
    simp only [U,V,cos_sub_pi]
    ring
  have hg : ∀ x, w x * cos x = cos x * w x := fun x => mul_comm _ _
  have ht : IntervalIntegrable (fun t => a t * V (t,0) / 2) volume 0 π :=
    Continuous.intervalIntegrable (by unfold V a; fun_prop) _ _
  have flux : ∀ t ∈ Ioo 0 π, HasDerivWithinAt (fun x => (1:ℝ)^2 * U (t,x)) (a t) (Ici 0) 0 := by
    intro t _
    have dw := (hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ)).neg.exp
    apply HasDerivAt.hasDerivWithinAt
    simpa [U,w] using dw.const_mul (a t)
  have eq := h (fun _ => -1) (fun _ => 1) U V w cos contDiff_const contDiff_const
    (bdConst _) (bdConst _) ⟨1, one_pos, fun _ => le_rfl⟩
    (by unfold w; fun_prop) (by fun_prop) weakU (by unfold V a; fun_prop)
    (by intro x; simp [V,a]) (fun t x _ => pde t x) π a pi_pos flux
    (by simp_rw [hf]; exact Integrable.const_mul hi _)
    (by simp_rw [hg]; exact hi) ht
  simp_rw [hf, hg, integral_const_mul, cosZero, mul_zero, sub_zero, zero_add] at eq
  exact (boundary ht).ne' eq
