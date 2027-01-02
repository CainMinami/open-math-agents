import OMAStatements.S_mo_204369_c2

open ProbabilityTheory hiding moment
open MeasureTheory Filter Set OMA.S_mo_204369_c2
open scoped Topology ENNReal NNReal Real
noncomputable section

private theorem inside {f : ℝ → ℝ} (h : Admissible f) (s : ℝ) :
    s ∈ interior (integrableExpSet (fun t : ℝ => -t) (mass f)) :=
  mem_interior_iff_mem_nhds.mpr (Eventually.of_forall h.2.2.2.1)

private theorem posL {f : ℝ → ℝ} (h : Admissible f) (s : ℝ) : 0 < laplace f s :=
  mgf_pos' h.2.2.1 (h.2.2.2.1 s)

private theorem entire {f : ℝ → ℝ} (h : Admissible f) (z : ℂ) :
    AnalyticAt ℂ (complexLaplace f) z :=
  analyticAt_complexMGF (inside h z.re)

private def cumul (f : ℝ → ℝ) (n : ℕ) :=
  iteratedDeriv (n+1) (fun s => Real.log (laplace f s))

private theorem recurrence {f : ℝ → ℝ} (h : Admissible f) : MomentSystem f (cumul f) := by
  let L := laplace f
  let A := fun s => Real.log (L s)
  have hl (x) : AnalyticAt ℝ L x := analyticAt_mgf (inside h x)
  have ha (x) : AnalyticAt ℝ A x := (hl x).log (posL h x)
  have e : deriv L = deriv A * L := by
    ext x
    change deriv L x = deriv (fun s => Real.log (L s)) x * L x
    rw [deriv.log (hl x).differentiableAt (posL h x).ne', div_mul_cancel₀ _ (posL h x).ne']
  have m (i s) : moment f i s = iteratedDeriv i L s := (iteratedDeriv_mgf (inside h s) i).symm
  intro n s
  simp_rw [m]
  rw [iteratedDeriv_succ', e, iteratedDeriv_mul (ha s).deriv.contDiffAt (hl s).contDiffAt]
  simp only [cumul, iteratedDeriv_succ', A, L]

private theorem uniq {f : ℝ → ℝ} (h : Admissible f) {K J} (hk : MomentSystem f K)
    (hj : MomentSystem f J) : K = J := by
  funext n s
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := (hk n s).symm.trans (hj n s)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have ee : (∑ i ∈ Finset.range n, (n.choose i : ℝ) * K i s * moment f (n-i) s) =
        ∑ i ∈ Finset.range n, (n.choose i : ℝ) * J i s * moment f (n-i) s := by
      exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    rw [ee] at e
    have en := add_left_cancel e
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at en
    have hn : moment f 0 s ≠ 0 := by simpa [moment, laplace, mgf] using (posL h s).ne'
    exact mul_right_cancel₀ hn en

private theorem tests {f : ℝ → ℝ} (hf : Admissible f) {K} (hk : MomentSystem f K)
    {p₀ : ℕ} (hp : 0 < p₀) :
    (Pointwise p₀ f ↔ ∀ n : ℕ, p₀ ≤ n+1 → Tendsto (K n) atBot (𝓝 0)) ∧
    (Uniform p₀ f ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atBot,
      ∀ n : ℕ, p₀ ≤ n+1 → |K n s| < ε) := by
  rw [uniq hf hk (recurrence hf)]
  refine ⟨⟨fun h n => h (n+1), ?_⟩, ⟨?_, ?_⟩⟩
  · rintro h (_ | n) hn
    · omega
    · exact h n hn
  · intro h ε hε
    filter_upwards [h ε hε] with s hs using fun n => hs (n+1)
  · intro h ε hε
    filter_upwards [h ε hε] with s hs
    rintro (_ | n) hn
    · omega
    · exact hs n hn

/- A uniform bound in the order at even one point gives the logarithm an
entire Taylor series there. Analytic continuation therefore excludes zeros. -/
private theorem zeroFree {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    {c : ℂ} (hc : F c ∈ Complex.slitPlane)
    (hb : ∀ᶠ n in atTop, ‖iteratedDeriv n (fun z => Complex.log (F z)) c‖ < 1) :
    ∀ z, F z ≠ 0 := by
  let A := fun z => Complex.log (F z)
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n A c / n.factorial)
  have rad : p.radius = ∞ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply p.le_radius_of_eventually_le 1
    have ht := (Real.summable_pow_div_factorial r).tendsto_atTop_zero
    filter_upwards [hb, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hr
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast]
    calc
      _ ≤ 1 / (n.factorial : ℝ) * (r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hn.le (by positivity)) (by positivity)
      _ = (r : ℝ)^n / n.factorial := by ring
      _ ≤ 1 := hr.le
  have ap (z : ℂ) : AnalyticAt ℂ p.sum z := by
    apply (p.hasFPowerSeriesOnBall (by rw [rad]; simp)).analyticAt_of_mem
    simp [rad]
  have ep : AnalyticOnNhd ℂ (fun z => Complex.exp (p.sum (z-c))) univ :=
    fun z _ => ((ap (z-c)).comp (f := fun w => w - c) (x := z) (analyticAt_id.sub analyticAt_const)).cexp
  have aa : AnalyticAt ℂ A c := (hF c).clog hc
  have eq : (fun z => Complex.exp (p.sum (z-c))) = F := by
    apply ep.eq_of_eventuallyEq (fun z _ => hF z) (z₀ := c)
    have nz := (hF c).continuousAt.eventually_ne (Complex.slitPlane_ne_zero hc)
    filter_upwards [aa.hasFPowerSeriesAt.eventually_hasSum_sub, nz] with z hz hn
    have e : p.sum (z-c) = A z := hz.tsum_eq
    rw [e, Complex.exp_log hn]
  intro z
  rw [← eq]
  exact Complex.exp_ne_zero _

private theorem realAxis {F : ℂ → ℂ} {g : ℝ → ℝ}
    (ha : ∀ x : ℝ, AnalyticAt ℂ F x) (hg : ∀ x : ℝ, AnalyticAt ℝ g x)
    (e : ∀ x : ℝ, F x = g x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n F (x : ℂ) = Complex.ofReal (iteratedDeriv n g x) := by
  induction n generalizing F g with
  | zero => simpa using e x
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    apply ih (fun y => (ha y).deriv) (fun y => (hg y).deriv)
    intro y
    have d := (ha y).differentiableAt.hasDerivAt.comp_ofReal
    simp_rw [e] at d
    exact d.unique (hg y).differentiableAt.hasDerivAt.ofReal_comp

private theorem uniform_zeroFree {f : ℝ → ℝ} (hf : Admissible f)
    {k : ℕ} (hu : Uniform k f) : ∀ z, complexLaplace f z ≠ 0 := by
  obtain ⟨s, hs⟩ := (hu 1 zero_lt_one).exists
  have axis (x : ℝ) : complexLaplace f x = (laplace f x : ℂ) := complexMGF_ofReal x
  have slit (x : ℝ) : complexLaplace f x ∈ Complex.slitPlane := by
    rw [axis, Complex.ofReal_mem_slitPlane]
    exact posL hf x
  apply zeroFree (entire hf) (slit s)
  filter_upwards [eventually_ge_atTop k] with n hn
  have eq := realAxis (F := fun z => Complex.log (complexLaplace f z))
    (g := fun y => Real.log (laplace f y))
    (fun y => (entire hf y).clog (slit y)) (fun y => analyticAt_cgf (inside hf y))
    (fun y => by rw [axis, Complex.ofReal_log (posL hf y).le]) n s
  rw [eq, Complex.norm_real, Real.norm_eq_abs]
  exact hs n hn

private def box (a b : ℝ) := (Ioc a b).indicator (fun _ => (1 : ℝ))

private theorem boxMass (a b) : mass (box a b) = volume.restrict (Ioc a b) := by
  rw [mass, ← withDensity_indicator_one measurableSet_Ioc]
  congr 1
  funext t
  by_cases ht : t ∈ Ioc a b <;> simp [box, ht]

private theorem boxTail (a b) : box a b =ᶠ[atTop] (fun _ => 0) := by
  filter_upwards [eventually_gt_atTop b] with t ht
  simp [box, ht.not_ge]

private theorem boxOK {a b : ℝ} (h : a < b) : Admissible (box a b) := by
  refine ⟨measurable_const.indicator measurableSet_Ioc, ?_, ?_, ?_, ?_⟩
  · intro t
    exact indicator_nonneg (fun _ _ => zero_le_one) t
  · rw [boxMass, Ne, Measure.restrict_eq_zero, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  · intro s
    rw [boxMass]
    exact (show Continuous (fun t : ℝ => Real.exp (s * -t)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · intro r
    apply tendsto_const_nhds.congr'
    filter_upwards [boxTail a b] with t ht
    simp [ht]

private theorem boxL {a b : ℝ} (h : a ≤ b) (s : ℝ) :
    laplace (box a b) s = ∫ t in a..b, Real.exp (s * -t) := by
  rw [laplace, mgf, boxMass, intervalIntegral.integral_of_le h]

private theorem leftLog {s : ℝ} (hs : s < 0) :
    Real.log (laplace (box (-1) 0) s) = Real.log (1 - Real.exp s) - Real.log s := by
  have d (x : ℝ) (_ : x ∈ uIcc (-1 : ℝ) 0) :
      HasDerivAt (fun t => Real.exp (s * -t) / (-s)) (Real.exp (s * -x)) x := by
    have H := (((hasDerivAt_id' x).neg.const_mul s).exp.div_const (-s))
    simpa [mul_div_cancel_right₀ _ hs.ne] using H
  have ht : 0 < 1 - Real.exp s := sub_pos.mpr (Real.exp_lt_one_iff.mpr hs)
  rw [boxL (by norm_num : (-1 : ℝ) ≤ 0), intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((show Continuous (fun t : ℝ => Real.exp (s * -t)) by fun_prop).intervalIntegrable _ _),
    ← sub_div]
  simp only [neg_zero, mul_zero, Real.exp_zero, neg_neg, mul_one]
  rw [Real.log_div ht.ne' (neg_ne_zero.mpr hs.ne), Real.log_neg_eq_log]

private theorem shiftLog (s : ℝ) :
    Real.log (laplace (box 0 1) s) = Real.log (laplace (box (-1) 0) s) - s := by
  have e : laplace (box 0 1) s = Real.exp (-s) * laplace (box (-1) 0) s := by
    rw [boxL (by norm_num : (0 : ℝ) ≤ 1), boxL (by norm_num : (-1 : ℝ) ≤ 0),
        ← intervalIntegral.integral_const_mul]
    have sh := intervalIntegral.integral_comp_add_right (a := -1) (b := 0)
      (fun t => Real.exp (s * -t)) 1
    norm_num only [neg_add_cancel, zero_add] at sh
    rw [← sh]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, Real.log_mul (Real.exp_pos _).ne' (posL (boxOK (by norm_num)) s).ne', Real.log_exp]
  ring

private theorem jets_eq {u v : ℝ → ℝ} (e : u =ᶠ[atBot] v) (n : ℕ) :
    iteratedDeriv n u =ᶠ[atBot] iteratedDeriv n v := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp e
  filter_upwards [eventually_lt_atBot a] with x hx
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [gt_mem_nhds hx] with y hy using ha y (le_of_lt hy)

/- Composition with exp(s) or 1/s. Each differentiation acts on the analytic
factor by multiplying its derivative by a function vanishing at zero. -/
private theorem jets_decay {u v : ℝ → ℝ} (hu : Tendsto u atBot (𝓝 0))
    (du : ∀ᶠ x in atBot, HasDerivAt u (v (u x)) x)
    (hv : AnalyticAt ℝ v 0) (zv : v 0 = 0)
    {w : ℝ → ℝ} (hw : AnalyticAt ℝ w 0) (zw : w 0 = 0) (n : ℕ) :
    Tendsto (iteratedDeriv n (w ∘ u)) atBot (𝓝 0) := by
  induction n generalizing w with
  | zero =>
    simpa [zw] using hw.continuousAt.tendsto.comp hu
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have e : deriv (w ∘ u) =ᶠ[atBot] (deriv w * v) ∘ u := by
      filter_upwards [du, hu.eventually hw.eventually_analyticAt] with x hx ha
      exact (ha.differentiableAt.hasDerivAt.comp x hx).deriv
    exact (ih (hw.deriv.mul hv) (by simp [zv])).congr' (jets_eq e n).symm

private theorem leftPoint : Pointwise 1 (box (-1) 0) := by
  rintro (_ | n) hn
  · omega
  let w := fun x : ℝ => Real.log (1-x)
  have hw : AnalyticAt ℝ w 0 :=
    (analyticAt_const.sub analyticAt_id).log (by simp)
  have h₁ := jets_decay (v := id) Real.tendsto_exp_atBot
    (Eventually.of_forall Real.hasDerivAt_exp) analyticAt_id rfl hw (by simp [w]) (n+1)
  have du : ∀ᶠ x : ℝ in atBot,
      HasDerivAt (fun t : ℝ => t⁻¹) (-((x⁻¹)^2)) x := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simpa [div_eq_mul_inv, inv_pow] using! (hasDerivAt_id' x).inv hx.ne
  have h₂ : Tendsto (iteratedDeriv (n+1) Real.log) atBot (𝓝 0) := by
    rw [iteratedDeriv_succ', Real.deriv_log']
    exact jets_decay (u := fun t : ℝ => t⁻¹) (v := fun t => -(t^2)) tendsto_inv_atBot_zero
      du (analyticAt_id.pow 2 |>.neg) (by simp) analyticAt_id rfl n
  have e : (fun s => Real.log (laplace (box (-1) 0) s)) =ᶠ[atBot] w ∘ Real.exp - Real.log := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx using leftLog hx
  apply Tendsto.congr' _ (show Tendsto
      (fun x => iteratedDeriv (n+1) (w ∘ Real.exp) x - iteratedDeriv (n+1) Real.log x)
      atBot (𝓝 0) from by simpa using h₁.sub h₂)
  filter_upwards [jets_eq e (n+1), eventually_lt_atBot (0 : ℝ),
    Real.tendsto_exp_atBot.eventually hw.eventually_analyticAt] with x he hx ha
  rw [he, iteratedDeriv_sub (ha.comp (f := Real.exp) (x := x)
    (analyticAt_id.rexp)).contDiffAt (Real.contDiffAt_log.mpr hx.ne)]

private theorem pointCounter : ¬ TailDetermined (Pointwise 1) := by
  intro hd
  have hl : Admissible (box (-1) 0) := boxOK (by norm_num)
  have hr : Admissible (box 0 1) := boxOK (by norm_num)
  have e := (boxTail (-1) 0).trans (boxTail 0 1).symm
  have hr' := (hd _ _ hl hr e).mp leftPoint 1 le_rfl
  have tl := leftPoint 1 le_rfl
  have h : Tendsto (fun x => iteratedDeriv 1 (fun s => Real.log (laplace (box 0 1) s)) x)
      atBot (𝓝 (0 - 1)) := by
    apply (tl.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr'
    apply Eventually.of_forall
    intro x
    rw [iteratedDeriv_one, iteratedDeriv_one, funext shiftLog]
    have ha : AnalyticAt ℝ (fun s => Real.log (laplace (box (-1) 0) s)) x :=
      analyticAt_cgf (inside hl x)
    exact (ha.differentiableAt.hasDerivAt.sub (hasDerivAt_id' x)).deriv.symm
  have := tendsto_nhds_unique hr' h
  norm_num at this

private def G (x : ℝ) := Real.exp (-(x^2))
private def C := π ^ (1/2 : ℝ)

private theorem posC : 0 < C := Real.rpow_pos_of_pos Real.pi_pos _
private theorem posG (x) : 0 < G x := Real.exp_pos _
private theorem measG : Measurable G := by unfold G; fun_prop

private theorem gaussC (z : ℂ) :
    complexLaplace G z = (C : ℂ) * Complex.exp (z^2/4) := by
  rw [complexLaplace, complexMGF, mass, integral_withDensity_eq_integral_toReal_smul
    measG.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e (x : ℝ) : (ENNReal.ofReal (G x)).toReal • Complex.exp (z * ↑(-x)) =
      Complex.exp ((-1 : ℂ) * (x : ℂ)^2 + (-z) * x + 0) := by
    rw [ENNReal.toReal_ofReal (posG x).le, Complex.real_smul, G, Complex.ofReal_exp,
      ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [e]
  rw [integral_cexp_quadratic (b := -1) (by norm_num), C, Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  simp
  ring_nf

private theorem gaussR (s : ℝ) : laplace G s = C * Real.exp (s^2/4) := by
  apply Complex.ofReal_injective
  have e : complexLaplace G s = (laplace G s : ℂ) := complexMGF_ofReal s
  rw [← e, gaussC]
  push_cast
  rfl

private theorem gaussOK : Admissible G := by
  have hn (s) : laplace G s ≠ 0 := by rw [gaussR]; exact (mul_pos posC (Real.exp_pos _)).ne'
  refine ⟨measG, fun x => (posG x).le, ?_, ?_, ?_⟩
  · intro h
    apply hn 0
    rw [laplace, h, mgf_zero_measure, Pi.zero_apply]
  · intro s
    by_contra h
    exact hn s (integral_undef h)
  · intro a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) Real.tendsto_exp_neg_atTop_nhds_zero
    · exact Eventually.of_forall fun x => (mul_pos (Real.exp_pos _) (posG x)).le
    · filter_upwards [eventually_ge_atTop (a+1), eventually_ge_atTop (0 : ℝ)] with t ht ht'
      rw [G, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right ht ht']

private theorem gaussU (k : ℕ) (hk : 3 ≤ k) : Uniform k G := by
  have e : (fun s => Real.log (laplace G s)) =
      (fun s : ℝ => Real.log C + s^2/4) := by
    ext s
    rw [gaussR, Real.log_mul posC.ne' (Real.exp_pos _).ne', Real.log_exp]
  intro ε he
  apply Eventually.of_forall
  intro s n hn
  have h : 0 < n := by omega
  rw [e, iteratedDeriv_const_add h, iteratedDeriv_div_const, iteratedDeriv_pow]
  have hz : Nat.descFactorial 2 n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  simpa [hz] using he

/- The symmetric interval has Fourier integral -2 at frequency 1. Choose
the height so that its contribution exactly cancels that of the Gaussian. -/
private def R := π/2 + π
private def B := box (-R) R
private def H := C * Real.exp (-1/4) / 2
private def pert (x : ℝ) := G x + H * B x
private theorem posH : 0 < H := by unfold H; have := posC; positivity
private theorem radPos : -R < R := by unfold R; linarith [Real.pi_pos]
private theorem bOK : Admissible B := boxOK radPos
private theorem pertPos (x) : 0 < pert x :=
  add_pos_of_pos_of_nonneg (posG x) (mul_nonneg posH.le (bOK.2.1 x))

private theorem pertTail : G =ᶠ[atTop] pert := by
  filter_upwards [boxTail (-R) R] with x hx
  simp [pert, B, hx]

private theorem pertMass :
    mass pert = mass G + ENNReal.ofReal H • mass B := by
  unfold mass
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_add_left measG.ennreal_ofReal]
  congr 1
  ext x
  simp only [pert, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_add (posG x).le
    (mul_nonneg posH.le (bOK.2.1 x)), ENNReal.ofReal_mul posH.le]

private theorem pertOK : Admissible pert := by
  refine ⟨measG.add (measurable_const.mul bOK.1), fun x => (pertPos x).le, ?_, ?_, ?_⟩
  · rw [pertMass]
    intro h
    apply gaussOK.2.2.1
    exact le_antisymm (h ▸ (Measure.le_add_right (le_refl (mass G)) : mass G ≤ mass G + ENNReal.ofReal H • mass B)) (Measure.zero_le _)
  · intro s
    rw [pertMass]
    exact (gaussOK.2.2.2.1 s).add_measure ((integrable_smul_measure
      (ENNReal.ofReal_pos.mpr posH).ne' ENNReal.ofReal_ne_top).mpr (bOK.2.2.2.1 s))
  · intro a
    apply (gaussOK.2.2.2.2 a).congr'
    filter_upwards [pertTail] with x hx using congrArg (Real.exp (a*x) * ·) hx

private theorem fourierBox : complexLaplace B (-Complex.I) = -2 := by
  rw [complexLaplace, complexMGF, B, boxMass, ← intervalIntegral.integral_of_le radPos.le]
  simp only [Complex.ofReal_neg, neg_mul_neg, mul_comm Complex.I]
  rw [integral_exp_mul_I_eq_sin, R, Real.sin_add_pi, Real.sin_pi_div_two]
  norm_num

private theorem pertZero : complexLaplace pert (-Complex.I) = 0 := by
  let u := fun t : ℝ => Complex.exp (-Complex.I * ↑(-t))
  have hu {f} (hf : Admissible f) : Integrable u (mass f) := by
    rw [← integrable_norm_iff (by unfold u; fun_prop)]
    simpa [u, Complex.norm_exp] using hf.2.2.2.1 0
  rw [complexLaplace, complexMGF, pertMass, integral_add_measure (hu gaussOK)
    ((integrable_smul_measure (ENNReal.ofReal_pos.mpr posH).ne' ENNReal.ofReal_ne_top).mpr (hu bOK)),
    integral_smul_measure, ENNReal.toReal_ofReal posH.le]
  change complexLaplace G (-Complex.I) + H • complexLaplace B (-Complex.I) = 0
  rw [gaussC, fourierBox, Complex.real_smul, neg_sq, Complex.I_sq, H]
  push_cast
  ring

/- Stability of the individual limits. The contribution of the discarded
left part to each moment, divided by the full transform, is smaller than
any exponential when the support is unbounded on the right. -/
private def Fast (u : ℝ → ℝ) :=
  ∀ a : ℝ, Tendsto (fun s => u s * Real.exp (a*s)) atBot (𝓝 0)

private def Controlled (v : ℝ → ℝ) :=
  ∃ c : ℝ, ∀ᶠ s in atBot, |v s| ≤ c * Real.exp (-s)

private theorem lowerL {f} (hf : Admissible f) (r : ℝ) {s : ℝ} (hs : s ≤ 0) :
    (mass f).real (Ioi r) * Real.exp (s * -r) ≤ laplace f s := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (mass f) := by simpa using hf.2.2.2.1 0
  let : IsFiniteMeasure (mass f) := (integrable_const_iff.mp hi).resolve_left one_ne_zero
  rw [← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _).integrableOn (hf.2.2.2.1 s).integrableOn
    measurableSet_Ioi (fun t ht => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (neg_le_neg (le_of_lt ht)) hs))).trans
        (setIntegral_le_integral (hf.2.2.2.1 s) (Eventually.of_forall fun _ => (Real.exp_pos _).le))

private def leftM (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (s : ℝ) :=
  ∫ t in Iic a, (-t)^n * Real.exp (s * -t) ∂mass f

private theorem leftMfast {f g} (hf : Admissible f) (hg : Admissible g)
    (hr : UnboundedRight f) (a : ℝ) (n : ℕ) :
    Fast (fun s => leftM g a n s / laplace f s) := by
  intro b
  let r := a - b + 1
  let c := (mass f).real (Ioi r)
  have hc : 0 < c := hr r
  let d := ∫ t in Iic a, ‖(-t : ℝ)^n‖ ∂mass g
  have hi : Integrable (fun t : ℝ => (-t)^n) (mass g) := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (inside hg 0) n
  have bound (s : ℝ) (hs : s ≤ 0) : |leftM g a n s| ≤ d * Real.exp (s * -a) := by
    rw [← Real.norm_eq_abs, leftM]
    apply (norm_integral_le_integral_norm _).trans
    unfold d
    rw [← integral_mul_const]
    apply setIntegral_mono_on
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (inside hg s) n).norm.integrableOn
      (hi.norm.mul_const _).integrableOn measurableSet_Iic
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (neg_le_neg ht) hs)) (norm_nonneg _)
  apply tendsto_zero_iff_abs_tendsto_zero _ |>.mpr
  have ht : Tendsto (fun s => d/c * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (d/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
  simp only [abs_mul, abs_div, abs_of_pos (posL hf s),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ d * Real.exp (s * -a) / (c * Real.exp (s * -r)) * Real.exp (b*s) :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ ((abs_nonneg _).trans (bound s hs)) (bound s hs)
          (mul_pos hc (Real.exp_pos _)) (lowerL hf r hs)) (Real.exp_pos _).le
    _ = d/c * Real.exp s := by
      rw [mul_div_mul_comm, mul_assoc, ← Real.exp_sub, ← Real.exp_add]
      congr 2
      unfold r
      ring

private theorem fastDiff {f g} (hf : Admissible f) (hg : Admissible g)
    (hr : UnboundedRight f) (e : f =ᶠ[atTop] g) (n : ℕ) :
    Fast (fun s => (moment g n s - moment f n s) / laplace f s) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp e
  have eq : (mass f).restrict (Ioi a) = (mass g).restrict (Ioi a) := by
    rw [mass, mass, restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ha t (le_of_lt ht)]
  have split {u} (h : Admissible u) (s : ℝ) : moment u n s =
      leftM u a n s + ∫ t in Ioi a, (-t)^n * Real.exp (s * -t) ∂mass u := by
    simpa only [compl_Iic, leftM, moment] using (integral_add_compl measurableSet_Iic
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (inside h s) n) (s := Iic a)).symm
  intro b
  have ht := (leftMfast hf hg hr a n b).sub (leftMfast hf hf hr a n b)
  simp only [sub_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro s
  dsimp only
  rw [split hg, split hf, eq, add_sub_add_right_eq_sub, sub_div, sub_mul]

private theorem controlPrev {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (h : Controlled (deriv u)) : Controlled u := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hc.and (eventually_le_atBot 0))
  have ca : 0 ≤ c := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (ha a le_rfl).1) (Real.exp_pos _)
  have up (v : ℝ → ℝ) (hd : Differentiable ℝ v)
      (hb : ∀ x ≤ a, - (c * Real.exp (-x)) ≤ deriv v x) (x : ℝ) (hx : x ≤ a) :
      v x ≤ (|v a| + c) * Real.exp (-x) := by
    let w := fun t => v t - c * Real.exp (-t)
    have dw (t) : HasDerivAt w (deriv v t - c * (Real.exp (-t) * -1)) t :=
      (hd t).hasDerivAt.sub ((hasDerivAt_id' t).neg.exp.const_mul c)
    have mono : MonotoneOn w (Iic a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic a)
        (fun t _ => (dw t).continuousAt.continuousWithinAt)
        (fun t _ => (dw t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(dw t).deriv]
      linarith [hb t (mem_Iic.mp (interior_subset ht))]
    have he := mono (show x ∈ Iic a from hx) (show a ∈ Iic a from mem_Iic.mpr le_rfl) hx
    unfold w at he
    have ht : 1 ≤ Real.exp (-x) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr (ha x hx).2)
    nlinarith [le_abs_self (v a), mul_nonneg ca (Real.exp_pos (-a)).le,
      mul_le_mul_of_nonneg_left ht (abs_nonneg (v a))]
  refine ⟨|u a| + c, ?_⟩
  filter_upwards [eventually_le_atBot a] with x hx
  have e := up (-u) hu.neg (fun t ht => by
    rw [deriv.neg]
    exact neg_le_neg ((le_abs_self _).trans (ha t ht).1)) x hx
  simp only [Pi.neg_apply, abs_neg] at e
  exact abs_le.mpr ⟨neg_le.mp e, up u hu (fun t ht => (abs_le.mp (ha t ht).1).1) x hx⟩

private theorem jetAnalytic {u : ℝ → ℝ} {s} (h : AnalyticAt ℝ u s) (n : ℕ) :
    AnalyticAt ℝ (iteratedDeriv n u) s := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem controlLog {f p} (hf : Admissible f) (hp : Pointwise p f)
    (n : ℕ) : Controlled (iteratedDeriv n (fun s => Real.log (laplace f s))) := by
  let u := fun s => Real.log (laplace f s)
  suffices ∀ k m : ℕ, p ≤ m + k → Controlled (iteratedDeriv m u) from
    this p n (by omega)
  intro k
  induction k with
  | zero =>
    intro m hm
    refine ⟨1, ?_⟩
    filter_upwards [((hp m (by omega)).abs.eventually (gt_mem_nhds
      (show |(0 : ℝ)| < 1 by simp))), eventually_le_atBot (0 : ℝ)] with s hs hs'
    rw [one_mul]
    exact hs.le.trans (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hs'))
  | succ k ih =>
    intro m hm
    apply controlPrev (fun s => (jetAnalytic (u := u) (analyticAt_cgf (inside hf s)) m).differentiableAt)
    rw [← iteratedDeriv_succ]
    exact ih (m+1) (by omega)

private theorem fastMul {u v : ℝ → ℝ} (hu : Fast u) (hv : Controlled v) (a : ℝ) :
    Tendsto (fun s => u s * v s * Real.exp (a*s)) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := hv
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht : Tendsto (fun s => |u s * Real.exp ((a-1)*s)| * c) atBot (𝓝 0) := by
    simpa using (hu (a-1)).abs.mul_const c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hc] with s hs
  simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [show (a - 1) * s = -s + a*s by ring, Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (abs_nonneg (u s))
    (Real.exp_pos (a*s)).le)]

private theorem sumZero {v : ℕ → ℝ → ℝ} {n : ℕ}
    (ht : ∀ i ≤ n, Tendsto (v i) atBot (𝓝 0)) :
    Tendsto (fun s => ∑ i ∈ Finset.range (n+1), v i s) atBot (𝓝 0) := by
  simpa using (tendsto_finsetSum (f := v) (a := fun _ => (0 : ℝ)) (Finset.range (n+1))
    fun i hi => ht i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

private def D (f g : ℝ → ℝ) (m : ℕ) :=
  (iteratedDeriv m (laplace g) - iteratedDeriv m (laplace f)) / laplace f

private theorem dAna {f g} (hf : Admissible f) (hg : Admissible g) (m : ℕ) (s : ℝ) :
    AnalyticAt ℝ (D f g m) s :=
  ((jetAnalytic (u := laplace g) (analyticAt_mgf (inside hg s)) m).sub
    (jetAnalytic (u := laplace f) (analyticAt_mgf (inside hf s)) m)).div
      (analyticAt_mgf (inside hf s)) (posL hf s).ne'

private theorem dDer {f g} (hf : Admissible f) (hg : Admissible g) (m : ℕ) :
    deriv (D f g m) = D f g (m+1) - D f g m * deriv (fun s => Real.log (laplace f s)) := by
  ext s
  have af : AnalyticAt ℝ (laplace f) s := analyticAt_mgf (inside hf s)
  have ag : AnalyticAt ℝ (laplace g) s := analyticAt_mgf (inside hg s)
  have h1 := (jetAnalytic ag m).differentiableAt
  have h2 := (jetAnalytic af m).differentiableAt
  have ne := (posL hf s).ne'
  unfold D
  rw [deriv_div (h1.sub h2) af.differentiableAt ne, deriv_sub h1 h2,
      iteratedDeriv_succ, iteratedDeriv_succ]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  rw [deriv.log af.differentiableAt ne]
  field_simp

private theorem dFast {f g p} (hf : Admissible f) (hg : Admissible g)
    (hr : UnboundedRight f) (e : f =ᶠ[atTop] g) (hp : Pointwise p f)
    (n m : ℕ) : Fast (iteratedDeriv n (D f g m)) := by
  let v := deriv (fun s => Real.log (laplace f s))
  have av (s) : AnalyticAt ℝ v s := (analyticAt_cgf (inside hf s)).deriv
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      have eq : iteratedDeriv 0 (D f g m) =
          (fun s => (moment g m s - moment f m s) / laplace f s) := by
        ext s
        simp only [iteratedDeriv_zero, D, Pi.div_apply, Pi.sub_apply, laplace,
          iteratedDeriv_mgf (inside hg s), iteratedDeriv_mgf (inside hf s), moment]
      rw [eq]
      exact fastDiff hf hg hr e m
    | succ n =>
      rw [iteratedDeriv_succ', dDer hf hg m]
      intro a
      let term (i : ℕ) (s : ℝ) := (n.choose i : ℝ) * iteratedDeriv i (D f g m) s *
        iteratedDeriv (n-i) v s * Real.exp (a*s)
      have ht : ∀ i ≤ n, Tendsto (term i) atBot (𝓝 0) := by
        intro i hi
        have hc : Controlled (iteratedDeriv (n-i) v) := by
          unfold v
          rw [← iteratedDeriv_succ']
          exact controlLog hf hp _
        have hu := (fastMul (ih i (by omega) m) hc a).const_mul (n.choose i : ℝ)
        simpa only [term, mul_assoc, mul_zero] using hu
      have hl := (ih n (by omega) (m+1) a).sub (sumZero ht)
      rw [sub_zero] at hl
      apply hl.congr'
      apply Eventually.of_forall
      intro s
      dsimp only
      rw [iteratedDeriv_sub (dAna hf hg (m+1) s).contDiffAt
        ((dAna hf hg m s).mul (av s)).contDiffAt,
        iteratedDeriv_mul (dAna hf hg m s).contDiffAt (av s).contDiffAt,
        sub_mul, Finset.sum_mul]

private theorem composeNull {u : ℝ → ℝ} (hu : ∀ s, AnalyticAt ℝ u s)
    (ht : ∀ i, Tendsto (iteratedDeriv i u) atBot (𝓝 0))
    (n : ℕ) {w : ℝ → ℝ} (hw : AnalyticAt ℝ w 0) :
    Tendsto (iteratedDeriv n (w ∘ u)) atBot (𝓝 (if n = 0 then w 0 else 0)) := by
  have tu : Tendsto u atBot (𝓝 0) := by simpa using ht 0
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases n with
    | zero => simpa using hw.continuousAt.tendsto.comp tu
    | succ n =>
      have ev := tu.eventually hw.eventually_analyticAt
      have ed : deriv (w ∘ u) =ᶠ[atBot] (deriv w ∘ u) * deriv u := by
        filter_upwards [ev] with x hx
        exact (hx.differentiableAt.hasDerivAt.comp x (hu x).differentiableAt.hasDerivAt).deriv
      let term (i : ℕ) (s : ℝ) := (n.choose i : ℝ) * iteratedDeriv i (deriv w ∘ u) s *
        iteratedDeriv (n-i) (deriv u) s
      have ht' : ∀ i ≤ n, Tendsto (term i) atBot (𝓝 0) := by
        intro i hi
        have h₁ := (ih i (by omega) hw.deriv).const_mul (n.choose i : ℝ)
        have h₂ := ht (n-i+1)
        rw [iteratedDeriv_succ'] at h₂
        simpa only [mul_zero, term] using h₁.mul h₂
      rw [iteratedDeriv_succ', if_neg (Nat.succ_ne_zero _)]
      apply (sumZero ht').congr'
      filter_upwards [ev, jets_eq ed n] with x hx he
      rw [he, iteratedDeriv_mul (hx.deriv.comp (f := u) (x := x) (hu x)).contDiffAt
        (hu x).deriv.contDiffAt]

private theorem transfer {f g p} (hf : Admissible f) (hg : Admissible g)
    (hr : UnboundedRight f) (e : f =ᶠ[atTop] g) (hp : Pointwise p f) : Pointwise p g := by
  let u := D f g 0
  let w := fun x : ℝ => Real.log (1+x)
  have ht (i) : Tendsto (iteratedDeriv i u) atBot (𝓝 0) := by
    simpa [u] using dFast hf hg hr e hp i 0 0
  have hw : AnalyticAt ℝ w 0 := (analyticAt_const.add analyticAt_id).log (by simp)
  have he : (fun s => Real.log (laplace g s)) - (fun s => Real.log (laplace f s)) = w ∘ u := by
    ext s
    have ne := (posL hf s).ne'
    have eq : 1 + u s = laplace g s / laplace f s := by
      simp only [u, D, iteratedDeriv_zero, Pi.div_apply, Pi.sub_apply]
      field_simp
      ring
    simp only [Pi.sub_apply, Function.comp_apply, w, eq, Real.log_div (posL hg s).ne' ne]
  intro n hn
  have hc := composeNull (dAna hf hg 0) ht n hw
  have hc' : Tendsto (iteratedDeriv n (w ∘ u)) atBot (𝓝 0) := by simpa [w] using hc
  rw [← he] at hc'
  have h := hc'.add (hp n hn)
  rw [add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro s
  have af : AnalyticAt ℝ (fun x => Real.log (laplace f x)) s := analyticAt_cgf (inside hf s)
  have ag : AnalyticAt ℝ (fun x => Real.log (laplace g x)) s := analyticAt_cgf (inside hg s)
  dsimp only
  rw [iteratedDeriv_sub ag.contDiffAt af.contDiffAt, sub_add_cancel]

private theorem gaussRight : UnboundedRight G := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (mass G) := by simpa using gaussOK.2.2.2.1 0
  let : IsFiniteMeasure (mass G) := (integrable_const_iff.mp hi).resolve_left one_ne_zero
  intro a
  apply ENNReal.toReal_pos _ (measure_ne_top (mass G) (Ioi a))
  rw [mass, Ne, withDensity_apply_eq_zero measG.ennreal_ofReal]
  have e : {x | ENNReal.ofReal (G x) ≠ 0} = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (posG x)).ne'
  rw [e, univ_inter, Real.volume_Ioi]
  exact ENNReal.top_ne_zero

private theorem pertPoint (k : ℕ) (hk : 3 ≤ k) : Pointwise k pert := by
  apply transfer gaussOK pertOK gaussRight pertTail
  intro n hn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [gaussU k hk ε he] with s hs
  simpa [Real.dist_eq] using hs n hn

theorem OMA.solution : type_of% @OMA.S_mo_204369_c2.main := by
  refine ⟨?_, ?_, pointCounter, G, pert, gaussOK, pertOK, posG, pertPos, pertTail,
    fun k hk => ⟨gaussU k hk, pertPoint k hk⟩, ?_⟩
  · intro f hf
    exact ⟨fun z _ => entire hf z, fun _ _ hu => uniform_zeroFree hf hu,
      ⟨cumul f, recurrence hf, fun _ hk => uniq hf hk (recurrence hf)⟩,
      fun _ hk _ hp => tests hf hk hp⟩
  · intro f g hf hg rf rg e p _
    exact ⟨transfer hf hg rf e, transfer hg hf rg e.symm⟩
  · intro k _ hu
    exact uniform_zeroFree pertOK hu _ pertZero

end
