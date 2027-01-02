import OMAStatements.S_mo_488086_c2

open UpperHalfPlane Function Filter ModularForm MatrixGroups CongruenceSubgroup
open scoped Topology
open OMA.S_mo_488086_c2

/-!
取平凡特征、一级模形式 F = Δ² 和 G = Δ²E₄。两者的首项均为 q²。
一阶括号的首项为 (24 · 2 − 28 · 2) q⁴。经 U₄ 后除以 q，极限为 −8。
分别对 F、G 施加 U₄ 时，四个平移的首项交替抵消。
对归一化后的函数用导数估计，可得右侧括号除以 q 后趋于零。
-/
namespace Counterexample
noncomputable section

private lemma level : (Gamma1 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  have h : Gamma1 1 = ⊤ := by
    ext A
    simp [Subsingleton.elim (A 0 0 : ZMod 1) 1, Subsingleton.elim (A 1 1 : ZMod 1) 1,
      Subsingleton.elim (A 1 0 : ZMod 1) 0]
  change (Gamma1 1).map (Matrix.SpecialLinearGroup.mapGL ℝ) = _
  rw [h]
  ext x
  simp [Subgroup.mem_map, MonoidHom.mem_range]

private lemma character {k : ℕ} (f : ModularForm (Gamma1 1) k) :
    HasCharacter 1 k f := by
  intro γ
  rw [Subsingleton.elim (Gamma0Map 1 γ) 1, map_one, one_smul]
  apply f.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ.val)
  rw [level]
  exact ⟨γ.val, rfl⟩

private def d : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
private def F : ModularForm (Gamma1 1) (↑(24 : ℕ)) :=
  ModularForm.mcast (by norm_num) (d.mul d) level

private lemma evalF (z : ℍ) : F z = discriminant z ^ 2 := by
  rw [pow_two]
  rfl

private def Q (z : ℍ) := Periodic.qParam 4 z ^ 2
private lemma Qne (z : ℍ) : Q z ≠ 0 :=
  pow_ne_zero _ (Complex.exp_ne_zero _)

private lemma phase (v : ℕ) (z : ℍ) :
    Periodic.qParam 1 (point 4 v z) ^ 2 = Q z * (-1 : ℂ)^v := by
  unfold Q Periodic.qParam
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  change _ * (_ * _ * _ * (((z : ℂ) + v) / (↑(4 : ℕ) : ℂ)) / _) = _
  push_cast
  ring

private lemma tends (v : ℕ) : Tendsto (point 4 v) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto im (comap im atTop) atTop := tendsto_comap
  simpa [comp_def, point, Complex.div_natCast_im] using h.atTop_div_const (by norm_num : (0:ℝ) < 4)

private lemma avg {f : ℍ → ℂ} {b : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ v, Tendsto (fun z => f (point 4 v z) / b z) atImInfty (𝓝 (a v))) :
    Tendsto (fun z => U 4 f z / b z) atImInfty
      (𝓝 ((4 : ℂ)⁻¹ * ∑ v ∈ Finset.range 4, a v)) := by
  refine ((tendsto_finsetSum (Finset.range 4) (fun v _ => h v)).const_mul (4 : ℂ)⁻¹).congr
    fun z => ?_
  simp [U, ← Finset.sum_div, mul_div_assoc]

open scoped Manifold
open Metric
open UpperHalfPlane hiding I
open Complex

-- 由单位圆盘上的 Schwarz 估计，全纯函数在无穷远有有限极限时导数趋于零。
private lemma flat {u : ℂ → ℂ} {a : ℂ}
    (hu : ∀ z : ℍ, DifferentiableAt ℂ u z)
    (ha : Tendsto (fun z : ℍ => u z) atImInfty (𝓝 a)) :
    Tendsto (fun z : ℍ => deriv u z) atImInfty (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h := Metric.tendsto_nhds.mp ha (ε / 3) (by positivity)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_comap.1 h)
  have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  filter_upwards [hi.eventually (eventually_ge_atTop (max b 0 + 1))] with z hz
  change max b 0 + 1 ≤ z.im at hz
  have aux (w : ℂ) (hw : w ∈ ball (z : ℂ) 1) : 0 < w.im ∧ dist (u w) a < ε / 3 := by
    have hw' := (le_abs_self _).trans (Complex.abs_im_le_norm ((z : ℂ) - w))
    rw [Complex.sub_im, ← dist_eq_norm, dist_comm] at hw'
    change z.im - w.im ≤ dist w (z : ℂ) at hw'
    have hl : max b 0 < w.im := by linarith [mem_ball.mp hw]
    have hp := (le_max_right b 0).trans_lt hl
    exact ⟨hp, hb w.im ((le_max_left b 0).trans hl.le) ⟨w,hp⟩ rfl⟩
  rw [dist_zero_right]
  have hd : DifferentiableOn ℂ u (ball (z : ℂ) 1) :=
    fun w hw => (hu ⟨w,(aux w hw).1⟩).differentiableWithinAt
  refine lt_of_le_of_lt (Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 2 * (ε/3))
    hd ?_ zero_lt_one) (by linarith)
  intro w hw
  rw [mem_closedBall]
  have hc := (aux z (mem_ball_self zero_lt_one)).2
  linarith [(aux w hw).2, dist_triangle_right (u w) (u z) a]

private lemma diffLead {f : ℍ → ℂ} (hf : MDiff f) {a : ℂ} (t : ℝ)
    (ha : Tendsto (fun z : ℍ => f z / Periodic.qParam t z ^ 2) atImInfty (𝓝 a)) :
    Tendsto (fun z : ℍ => Derivative.normalizedDerivOfComplex f z / Periodic.qParam t z ^ 2) atImInfty
      (𝓝 ((2 * Real.pi * Complex.I)⁻¹ * (a * (2 * (2 * Real.pi * Complex.I / t))))) := by
  let p := fun w : ℂ => Periodic.qParam t w ^ 2
  let L : ℂ := 2 * (2 * Real.pi * Complex.I / t)
  have hp (w : ℂ) : HasDerivAt p (p w * L) w := by
    have h := (((hasDerivAt_id' w).const_mul (2 * Real.pi * Complex.I)).div_const (t : ℂ)).cexp.pow 2
    convert! h using 1
    unfold p L Periodic.qParam
    push_cast
    ring
  have hn (w : ℂ) : p w ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  let u := (f ∘ ofComplex) / p
  have hu (z : ℍ) := (mdifferentiableAt_iff.mp (hf z)).hasDerivAt.div (hp z) (hn z)
  have hl := flat (u := u) (fun z => (hu z).differentiableAt)
    (a := a) (by simpa [u,p] using ha)
  have H := (hl.add (ha.mul_const L)).const_mul (2 * Real.pi * Complex.I)⁻¹
  rw [zero_add] at H
  refine H.congr fun z => ?_
  change _ * (deriv ((f ∘ ofComplex) / p) z + f z / p z * L) = _ / p z
  rw [(hu z).deriv, comp_apply, ofComplex_apply]
  unfold Derivative.normalizedDerivOfComplex
  field_simp [hn]
  ring

private lemma holoU {f : ℍ → ℂ} (hf : MDiff f) : MDiff (U 4 f) := by
  intro z
  rw [mdifferentiableAt_iff]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro v _
  have h := mdifferentiableAt_iff.mp (hf (point 4 v z))
  let A := fun w : ℂ => (w + v) / (↑(4 : ℕ) : ℂ)
  have ha : DifferentiableAt ℂ A z := by unfold A; fun_prop
  refine (h.comp (z : ℂ) ha).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
  change f (point 4 v (ofComplex w)) = f (ofComplex (A w))
  rw [ofComplex_apply_of_im_pos hw]
  exact congrArg f (ofComplex_apply (point 4 v ⟨w,hw⟩)).symm

private def G : ModularForm (Gamma1 1) (↑(28 : ℕ)) :=
  ModularForm.mcast (by norm_num) ((d.mul d).mul E₄) level

private def P (z : ℍ) := Periodic.qParam 1 z ^ 2

private lemma firstF : Tendsto (fun z => F z / P z) atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.pow 2
  rw [one_pow] at h
  refine h.congr fun z => ?_
  rw [evalF, discriminant_eq_q_prod, mul_pow, eq_div_iff (show P z ≠ 0 from
    pow_ne_zero _ (Complex.exp_ne_zero _))]
  exact mul_comm _ _

private lemma firstG : Tendsto (fun z => G z / P z) atImInfty (𝓝 1) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have he : cuspFunction 1 E₄ 0 = 1 := by
    simpa [qExpansion_coeff, E₄] using
      EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) (by decide)
  have h := ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [he] at h
  have ht : Tendsto E₄ atImInfty (𝓝 1) := h.congr fun z =>
    SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  have hl := firstF.mul ht
  rw [one_mul] at hl
  refine hl.congr fun z => ?_
  rw [div_mul_eq_mul_div]
  rfl

private lemma firstD {f : ℍ → ℂ} (hf : MDiff f)
    (h : Tendsto (fun z => f z / P z) atImInfty (𝓝 1)) :
    Tendsto (fun z => Derivative.normalizedDerivOfComplex f z / P z) atImInfty (𝓝 2) := by
  have H := diffLead hf 1 h
  rw [show (2 * Real.pi * Complex.I)⁻¹ * (1 * (2 * (2 * Real.pi * Complex.I / (↑(1:ℝ) : ℂ)))) =
    (2 : ℂ) by push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]] at H
  exact H

private lemma vanish {f : ℍ → ℂ}
    (h : Tendsto (fun z => f z / P z) atImInfty (𝓝 1)) :
    Tendsto (fun z => U 4 f z / Q z) atImInfty (𝓝 0) := by
  have ht := avg (f := f) (b := Q) (a := fun v => (-1 : ℂ)^v) (fun v => by
    have H := (h.comp (tends v)).mul_const ((-1 : ℂ)^v)
    rw [one_mul] at H
    refine H.congr fun z => ?_
    simp only [comp_apply, P, phase]
    field_simp [Qne])
  norm_num [Finset.sum_range_succ] at ht
  exact ht

private lemma bracketLimit {f g : ℍ → ℂ} {p : ℍ → ℂ} {a b x y : ℂ}
    (hf : Tendsto (fun z => f z / p z) atImInfty (𝓝 a))
    (hg : Tendsto (fun z => g z / p z) atImInfty (𝓝 b))
    (df : Tendsto (fun z => Derivative.normalizedDerivOfComplex f z / p z) atImInfty (𝓝 x))
    (dg : Tendsto (fun z => Derivative.normalizedDerivOfComplex g z / p z) atImInfty (𝓝 y)) :
    Tendsto (fun z => bracket 24 28 1 f g z / p z ^ 2)
      atImInfty (𝓝 (24 * a * y - 28 * x * b)) := by
  refine (((hf.const_mul 24).mul dg).sub ((df.const_mul 28).mul hg)).congr fun z => ?_
  norm_num [bracket, Finset.sum_range_succ, Nat.choose_one_right]
  ring

private lemma leftLimit :
    Tendsto (fun z => U 4 (bracket 24 28 1 F G) z / Q z ^ 2) atImInfty (𝓝 (-8)) := by
  have h := bracketLimit firstF firstG (firstD F.holo' firstF) (firstD G.holo' firstG)
  norm_num at h
  have ht := avg (f := bracket 24 28 1 F G) (b := fun z => Q z ^ 2)
    (a := fun _ => (-8 : ℂ)) (fun v => by
      refine (h.comp (tends v)).congr fun z => ?_
      simp only [comp_apply, P, phase, mul_pow]
      rw [← pow_mul, Nat.mul_comm v 2, pow_mul]
      norm_num)
  norm_num [Finset.sum_range_succ] at ht
  exact ht

private lemma rightLimit :
    Tendsto (fun z => bracket 24 28 1 (U 4 F) (U 4 G) z / Q z ^ 2) atImInfty (𝓝 0) := by
  have h := bracketLimit (vanish firstF) (vanish firstG)
    (diffLead (holoU F.holo') 4 (vanish firstF))
    (diffLead (holoU G.holo') 4 (vanish firstG))
  simpa using h

end
end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488086_c2.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 zero_lt_one 1 24 28 (by decide) (by decide) 1 4 F G
    (character F) (character G)
  have hr := rightLimit.const_mul c
  rw [mul_zero] at hr
  have he := tendsto_nhds_unique leftLimit (hr.congr fun z => by
    rw [hc, mul_div_assoc])
  norm_num at he
