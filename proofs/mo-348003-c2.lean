import OMAStatements.S_mo_348003_c2

open Metric Filter Set Function FormalMultilinearSeries
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_348003_c2

noncomputable section

variable {F : ℂ → ℂ}

private lemma B_zero (F : ℂ → ℂ) : B F 0 = 1 := by
  simp [B, m]

private lemma growth (h : AnalyticAt ℂ F 0) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ n, ‖m F n‖ ≤ C * K ^ n := by
  have ha : AnalyticAt ℂ (fun z => 1 + (F z - F 0)) 0 :=
    analyticAt_const.add (h.sub analyticAt_const)
  obtain ⟨r, hr⟩ := ha.hasFPowerSeriesAt
  obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp ht)
  obtain ⟨C, hC, hb⟩ := (ofScalars ℂ (m F)).norm_mul_pow_le_of_lt_radius
    (ht'.trans_le hr.r_le)
  refine ⟨(t : ℝ)⁻¹, C, by positivity, hC, fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [ofScalars_norm] using hb n

private lemma majorant {K C : ℝ} (hb : ∀ n, ‖m F n‖ ≤ C * K ^ n)
    (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ‖m F n / (n.factorial : ℂ)‖ * x ^ n ≤ C * ((K*x)^n / n.factorial) := by
  rw [norm_div, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ C * K ^ n / n.factorial * x ^ n := by gcongr; exact hb n
    _ = _ := by ring

private lemma B_series (h : AnalyticAt ℂ F 0) :
    HasFPowerSeriesOnBall (B F) (ofScalars ℂ (fun n => m F n / n.factorial)) 0 ⊤ := by
  obtain ⟨K, C, _, _, hb⟩ := growth h
  let p := ofScalars ℂ (fun n => m F n / n.factorial)
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (K * r)).mul_left C)
    simpa only [p, ofScalars_norm] using majorant hb r r.coe_nonneg n
  have hp := p.hasFPowerSeriesOnBall (by rw [hr]; simp)
  rw [hr] at hp
  exact hp

private lemma B_entire (h : AnalyticAt ℂ F 0) : Differentiable ℂ (B F) := by
  intro z
  exact ((B_series h).analyticAt_of_mem (by simp)).differentiableAt

private lemma B_deriv (h : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv n (B F) 0 = m F n := by
  rw [iteratedDeriv_eq_iteratedFDeriv, ← (B_series h).factorial_smul]
  simp only [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private lemma B_bound (h : AnalyticAt ℂ F 0) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ z, ‖B F z‖ ≤ C * Real.exp (K * ‖z‖) := by
  obtain ⟨K, C, hK, hC, hb⟩ := growth h
  refine ⟨K, C, hK, hC, fun z => ?_⟩
  have hs := (B_series h).hasSum (y := z) (by simp)
  rw [zero_add] at hs
  rw [Real.exp_eq_exp_ℝ]
  refine hs.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp (K * ‖z‖)).mul_left C)
    (fun n => ?_)
  simpa only [ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow] using
    majorant hb ‖z‖ (norm_nonneg _) n

private lemma pole (a d : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => d * (1 / (z - a))) 0 =
      -(n.factorial : ℂ) * (d / a ^ (n + 1)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const n (fun z : ℂ => 1 / z) a]
  have he := iteratedDerivWithin_one_div (𝕜 := ℂ) n isOpen_univ (mem_univ (0 - a))
  rw [iteratedDerivWithin_univ] at he
  dsimp only at he ⊢
  rw [he, show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    zero_sub, neg_pow a, pow_succ (-1 : ℂ), mul_neg_one, neg_mul, inv_neg, mul_inv]
  have hu : (-1 : ℂ) ^ n ≠ 0 := by simp
  field_simp


private lemma factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ), (∀ a, a ∈ S ↔ ‖a‖ ≤ R ∧ f a = 0) ∧
      AnalyticOnNhd ℂ g (closedBall 0 R) ∧ (∀ z ∈ closedBall 0 R, g z ≠ 0) ∧
      f =ᶠ[𝓝 0] fun z => (∏ a ∈ S, (z - a) ^ analyticOrderNatAt f a) * g z := by
  classical
  let U := closedBall (0 : ℂ) R
  have hU : U ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ hR
  have hz := mem_of_mem_nhds hU
  have ha : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have ho (a : ℂ) : analyticOrderAt f a ≠ ⊤ := by
    have hall : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
    apply hall.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 0) (mem_univ a)
    rw [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]
    simp
  have hn (a : U) : meromorphicOrderAt f a ≠ ⊤ := by
    rw [(hf.analyticAt _).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (ho a)]
    simp
  let D := MeromorphicOn.divisor f U
  have hd (a : ℂ) (ha' : a ∈ U) : D a = (analyticOrderNatAt f a : ℤ) := by
    unfold D
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha ha',
      ← Nat.cast_analyticOrderNatAt (ho a)]
    simp
  have hfin := D.finiteSupport (isCompact_closedBall _ _)
  let S := hfin.toFinset
  have hS (a : ℂ) : a ∈ S ↔ a ∈ U ∧ f a = 0 := by
    rw [Finite.mem_toFinset]
    change a ∈ Function.support (MeromorphicOn.divisor f U) ↔ _
    rw [← ha.meromorphicNFOn.zero_set_eq_divisor_support hn]
    rfl
  obtain ⟨g, hg, hgn, he⟩ := ha.meromorphicOn.extract_zeros_poles hn hfin
  refine ⟨S, g, fun a => by simpa [U, mem_closedBall_zero_iff] using hS a,
    hg, fun z h => hgn ⟨z, h⟩, ?_⟩
  have hφ : AnalyticAt ℂ (∏ᶠ a, (· - a) ^ D a) 0 :=
    FactorizedRational.analyticAt (by rw [hd 0 hz]; simp)
  have hp := hφ.smul (hg 0 hz)
  have hacc : AccPt (0 : ℂ) (𝓟 U) :=
    accPt_iff_frequently_nhdsNE.mpr
      ((show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ U from mem_nhdsWithin_of_mem_nhds hU).frequently)
  have he' := ((hf.analyticAt 0).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hp.meromorphicNFAt).mp ((hf.analyticAt 0).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      hp.meromorphicAt hz hacc he)
  refine he'.trans (Eventually.of_forall fun z => ?_)
  change (∏ᶠ a, (· - a) ^ D a) z * g z = _
  dsimp only
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _
    (by simp [FactorizedRational.mulSupport, S]), Finset.prod_apply]
  congr 1
  refine Finset.prod_congr rfl fun a ha' => ?_
  simp [hd a ((hS a).mp ha').1]

private lemma log_split {f g : ℂ → ℂ} {S : Finset ℂ} {d : ℂ → ℕ}
    (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[𝓝 0] fun z => (∏ a ∈ S, (z - a) ^ d a) * g z) :
    deriv (Complex.log ∘ f) =ᶠ[𝓝 0]
      fun z => (∑ a ∈ S, (d a : ℂ) * (1 / (z - a))) + logDeriv g z := by
  have hu : ∀ᶠ z in 𝓝 0, f z ∈ Complex.slitPlane :=
    hf.continuous.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (h0.symm ▸ Complex.one_mem_slitPlane))
  filter_upwards [hu, he, logDeriv_congr_nhds he, hg.eventually_analyticAt] with z hz hez he' hg'
  have hn : (∏ a ∈ S, (z - a) ^ d a) * g z ≠ 0 := by
    rw [← hez]
    exact Complex.slitPlane_ne_zero hz
  obtain ⟨hp, hgz⟩ := mul_ne_zero_iff.mp hn
  have hd (a : ℂ) (_ : a ∈ S) : DifferentiableAt ℂ (fun x => (x - a) ^ d a) z := by
    fun_prop
  rw [Complex.deriv_log_comp_eq_logDeriv (hf z) hz, he',
    logDeriv_mul z hp hgz (.fun_finsetProd hd) hg'.differentiableAt,
    logDeriv_prod (f := fun a x => (x - a) ^ d a) (Finset.prod_ne_zero_iff.mp hp) hd]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [logDeriv_fun_pow (f := fun x => x - a) (by fun_prop)]
  simp [logDeriv_apply]

private lemma cauchy {u : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hu : AnalyticOnNhd ℂ u (closedBall 0 R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖iteratedDeriv n u 0 / (n.factorial : ℂ)‖ ≤ C / R ^ n := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max C 1, by positivity, fun n => ?_⟩
  have hd : DiffContOnCl ℂ u (ball 0 R) :=
    (hu.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hd
    (fun z hz => (hC z (sphere_subset_closedBall hz)).trans (le_max_left C 1))
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

private lemma all_expansions (h : AnalyticAt ℂ F 0) : expansion F := by
  intro R hR
  have hf := B_entire h
  have h0 := B_zero F
  obtain ⟨S, g, hS, hg, hn, he⟩ := factor hf (by rw [h0]; simp) hR
  have hu : AnalyticOnNhd ℂ (logDeriv g) (closedBall 0 R) :=
    fun z hz => (hg z hz).deriv.div (hg z hz) (hn z hz)
  obtain ⟨C, hC, hb⟩ := cauchy hR hu
  refine ⟨S, hS, C, hC, fun n => ?_⟩
  have hz : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  let d := analyticOrderNatAt (B F)
  have hd (a : ℂ) (ha : a ∈ S) :
      ContDiffAt ℂ n (fun z => (d a : ℂ) * (1 / (z - a))) 0 := by
    have ha0 : (0 : ℂ) - a ≠ 0 := by
      intro heq
      have hfa := ((hS a).mp ha).2
      rw [← sub_eq_zero.mp heq, h0] at hfa
      exact one_ne_zero hfa
    fun_prop (disch := assumption)
  have heq := log_split hf h0 (hg 0 hz) he
  unfold c
  rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n,
    iteratedDeriv_fun_add (ContDiffAt.sum hd) (hu 0 hz).contDiffAt,
    iteratedDeriv_fun_sum hd]
  simp only [pole, ← Finset.mul_sum]
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  convert hb n using 2
  unfold d
  field_simp
  ring

/- 若 B 无零点，积分 B'/B 得到一个整函数对数。
   用 Borel–Carathéodory 和 Cauchy 估计控制其二阶导数。 -/
private lemma log_exists {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ z, f z ≠ 0) (h0 : f 0 = 1) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ u 0 = 0 ∧
      deriv u = logDeriv f ∧ ∀ z, f z = Complex.exp (u z) := by
  have hd : Differentiable ℂ (logDeriv f) := hf.deriv.div hf hn
  obtain ⟨u, hu0, hu⟩ := hd.isExactOn_univ.with_val_at 0 0
  have du : Differentiable ℂ u := fun z => (hu z (mem_univ z)).differentiableAt
  have he : deriv u = logDeriv f := funext fun z => (hu z (mem_univ z)).deriv
  refine ⟨u, du, hu0, he, ?_⟩
  have hlog : EqOn (logDeriv f) (logDeriv (Complex.exp ∘ u)) univ := by
    intro z _
    rw [logDeriv_comp (Complex.differentiable_exp _) (du z), Complex.logDeriv_exp, he,
      Pi.one_apply, one_mul]
  obtain ⟨w, _, hw⟩ := (logDeriv_eqOn_iff hf.differentiableOn
    (Complex.differentiable_exp.comp du).differentiableOn isOpen_univ isPreconnected_univ
    (fun z _ => Complex.exp_ne_zero _) (fun z _ => hn z)).mp hlog
  have hw1 : w = 1 := by simpa [h0, hu0] using (hw (mem_univ 0)).symm
  intro z
  simpa [hw1] using hw (mem_univ z)

private lemma small_second {u : ℂ → ℂ} (hu : Differentiable ℂ u) (h0 : u 0 = 0)
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hb : ∀ z, Real.exp (u z).re ≤ C * Real.exp (K * ‖z‖)) :
    iteratedDeriv 2 u 0 = 0 := by
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  let A := C + 2 * K
  have ha : 0 < A := by unfold A; positivity
  let r := max 1 ((4*A + 1) / ‖iteratedDeriv 2 u 0‖)
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 < r := by linarith
  have hbound : MapsTo u (ball 0 (2*r)) {z | z.re ≤ A*r} := by
    intro z hz
    change (u z).re ≤ A*r
    rw [← Real.exp_le_exp]
    apply (hb z).trans
    have hc : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    have hz' := mem_ball_zero_iff.mp hz
    unfold A
    nlinarith
  have hcircle (z : ℂ) (hz : z ∈ sphere 0 r) : ‖u z‖ ≤ 2 * (A*r) := by
    have hz' : ‖z‖ = r := by simpa [mem_sphere] using hz
    have hmem : z ∈ ball (0 : ℂ) (2*r) := mem_ball_zero_iff.mpr (by linarith)
    apply (Complex.borelCaratheodory_zero (by positivity) hu.differentiableOn
      hbound (by positivity) hmem h0).trans
    rw [hz', show 2*r-r = r by ring, mul_div_cancel_right₀ _ hr0.ne']
  have hle := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr0
    hu.differentiableOn.diffContOnCl hcircle
  norm_num [Nat.factorial] at hle
  rw [le_div_iff₀ (by positivity)] at hle
  have hbig : 4*A + 1 ≤ r * ‖iteratedDeriv 2 u 0‖ :=
    (div_le_iff₀ hpos).mp (le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right hbig hr0.le]

private lemma has_zero (h : AnalyticAt ℂ F 0) (hm : m F 2 ≠ m F 1 ^ 2) :
    ∃ a : ℂ, B F a = 0 := by
  by_contra! hn
  have hf := B_entire h
  obtain ⟨u, hu, hu0, hd, he⟩ := log_exists hf hn (B_zero F)
  obtain ⟨K, C, hK, hC, hb⟩ := B_bound h
  have h2 := small_second hu hu0 hK hC (fun z => by
    rw [← Complex.norm_exp, ← he z]
    exact hb z)
  have hq := ((hf.deriv 0).hasDerivAt.div (hf 0).hasDerivAt (hn 0)).deriv
  have h1 : deriv (B F) 0 = m F 1 := by simpa using B_deriv h 1
  have h2' : deriv (deriv (B F)) 0 = m F 2 := by
    simpa [iteratedDeriv_succ'] using B_deriv h 2
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd, iteratedDeriv_one] at h2
  change deriv (deriv (B F) / B F) 0 = 0 at h2
  rw [hq, h2', h1, B_zero] at h2
  exact hm (by simpa [sq, sub_eq_zero] using h2)

/- 对根式在原点的解析分支，将平方恒等式微分两次。 -/
private lemma radical_data :
    AnalyticAt ℂ radical 0 ∧ m radical 1 = 3/4 ∧ m radical 2 = 3 := by
  let P : ℂ → ℂ := fun z => 1 - 14*z + z^2
  let q : ℂ → ℂ := Complex.sqrt ∘ P
  have hp : AnalyticAt ℂ P 0 := by unfold P; fun_prop
  have hq : AnalyticAt ℂ q 0 := by
    apply AnalyticAt.comp _ hp
    apply Complex.differentiableOn_sqrt.analyticAt
    exact Complex.isOpen_slitPlane.mem_nhds (by simp [P])
  have hq0 : q 0 = 1 := by simp [q, P, Complex.sqrt]
  have hsq : (fun z => q z ^ 2) = P := by
    ext z
    change ((P z) ^ ((2 : ℂ)⁻¹)) ^ 2 = P z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hdiff : (fun z => 2 * q z * deriv q z) =ᶠ[𝓝 0] fun z => -14 + 2*z := by
    filter_upwards [hq.eventually_analyticAt] with z hz
    have h1 := hz.differentiableAt.hasDerivAt.fun_pow 2
    rw [hsq] at h1
    have h2 := (((hasDerivAt_id' z).const_mul 14).const_sub 1).add
      ((hasDerivAt_id' z).fun_pow 2)
    simpa [P] using h1.unique h2
  have hq1 : deriv q 0 = -7 := by
    have H := hdiff.eq_of_nhds
    simp only [hq0] at H
    linear_combination H / 2
  have hq2 : deriv (deriv q) 0 = -48 := by
    have hl := (hq.differentiableAt.hasDerivAt.const_mul 2).fun_mul
      hq.deriv.differentiableAt.hasDerivAt
    have hr := ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (-14)
    have H := hl.unique (hr.congr_of_eventuallyEq hdiff)
    rw [hq0, hq1] at H
    linear_combination H / 2
  have ha : AnalyticAt ℂ radical 0 := by
    change AnalyticAt ℂ (fun z => (-1 - z - q z) / 8) 0
    fun_prop (disch := norm_num)
  let A : ℂ → ℂ := fun z => 1 + (radical z - radical 0)
  have he : deriv A =ᶠ[𝓝 0] fun z => (-1 - deriv q z) / 8 := by
    filter_upwards [hq.eventually_analyticAt] with z hz
    have H := ((((hasDerivAt_id' z).const_sub (-1)).sub
      hz.differentiableAt.hasDerivAt).div_const 8).sub_const (radical 0)
    exact (H.const_add 1).deriv
  refine ⟨ha, ?_, ?_⟩
  · change iteratedDeriv 1 A 0 / _ = _
    rw [iteratedDeriv_one, he.eq_of_nhds]
    norm_num [hq1]
  · change iteratedDeriv (1 + 1) A 0 / _ = _
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      he.deriv_eq, deriv_div_const, deriv_const_sub, hq2]
    norm_num [Nat.factorial]

private lemma first_circle (h : expansion F) (hz : ∃ a, B F a = 0) : leading F := by
  classical
  obtain ⟨a, ha⟩ := hz
  let T := ‖a‖ + 1
  have ht : ‖a‖ < T := by unfold T; linarith
  obtain ⟨S, hS, _⟩ := h T ((norm_nonneg a).trans_lt ht)
  have haS := (hS a).mpr ⟨ht.le, ha⟩
  obtain ⟨b, hb, hmin⟩ := S.exists_min_image (fun z => ‖z‖) ⟨a, haS⟩
  have hb0 : 0 < ‖b‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hz' := ((hS b).mp hb).2
    rw [he, B_zero] at hz'
    exact one_ne_zero hz'
  have hbt := (hmin a haS).trans_lt ht
  obtain ⟨R, hR, hRT, hgap⟩ :
      ∃ R : ℝ, ‖b‖ < R ∧ R ≤ T ∧ ∀ z ∈ S, ‖z‖ ≤ R → ‖z‖ = ‖b‖ := by
    let L := S.filter (fun z => ‖b‖ < ‖z‖)
    by_cases hL : L.Nonempty
    · obtain ⟨y, hy, hymin⟩ := L.exists_min_image (fun z => ‖z‖) hL
      obtain ⟨hyS, hby⟩ := Finset.mem_filter.mp hy
      obtain ⟨R, hbR, hRy⟩ := exists_between hby
      refine ⟨R, hbR, hRy.le.trans ((hS y).mp hyS).1, fun z hzS hzR => ?_⟩
      exact le_antisymm (le_of_not_gt fun hlt =>
        (hRy.trans_le (hymin z (Finset.mem_filter.mpr ⟨hzS, hlt⟩))).not_ge hzR) (hmin z hzS)
    · refine ⟨T, hbt, le_rfl, fun z hzS _ => ?_⟩
      exact le_antisymm (le_of_not_gt fun hlt =>
        hL ⟨z, Finset.mem_filter.mpr ⟨hzS, hlt⟩⟩) (hmin z hzS)
  obtain ⟨D, hD, hest⟩ := h R (hb0.trans hR)
  refine ⟨‖b‖, R, D, hb0, hR, ⟨b, (hD b).mpr ⟨hR.le, ((hS b).mp hb).2⟩⟩,
    hD, fun z hzD => ?_, hest⟩
  obtain ⟨hzR, hz0⟩ := (hD z).mp hzD
  exact hgap z ((hS z).mpr ⟨hzR.trans hRT, hz0⟩) hzR

end
end OMA.S_mo_348003_c2

open OMA.S_mo_348003_c2

theorem OMA.solution : type_of% @OMA.S_mo_348003_c2.main := by
  obtain ⟨ha, h1, h2⟩ := radical_data
  have he := all_expansions ha
  exact ⟨fun _ => all_expansions, he, first_circle he (has_zero ha (by rw [h1, h2]; norm_num))⟩
