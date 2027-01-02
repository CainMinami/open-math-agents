import OMAStatements.S_mo_130276_c2

open Filter Topology MeasureTheory Set ContinuousLinearMap
open scoped Convolution ContDiff BoundedContinuousFunction
noncomputable section
namespace Density130276

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : ContDiffBump (0 : ℝ)) {f : ℝ → E}

def avg (f : ℝ → E) : ℝ → E := p.normed volume ⋆[lsmul ℝ ℝ, volume] f

lemma smooth (hf : MemLp f 2) : ContDiff ℝ ∞ (avg p f) :=
  p.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    p.contDiff_normed (hf.locallyIntegrable (by norm_num))

lemma avgInt (hf : MemLp f 2) (x : ℝ) :
    Integrable (fun t => p.normed volume t • f (x - t)) :=
  (p.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    p.continuous_normed (hf.locallyIntegrable (by norm_num)) x).integrable

lemma avg_sub {g : ℝ → E} (hf : MemLp f 2) (hg : MemLp g 2) (x : ℝ) :
    avg p (f - g) x = avg p f x - avg p g x := by
  simp only [avg, convolution_lsmul, Pi.sub_apply, smul_sub]
  exact integral_sub (avgInt p hf x) (avgInt p hg x)

/- Jensen's inequality for this kernel, from the supporting line to the square. -/
lemma avg_sq (hf : MemLp f 2) (x : ℝ) :
    ‖avg p f x‖ ^ 2 ≤ avg p (fun y => ‖f y‖ ^ 2) x := by
  let k := p.normed (volume : Measure ℝ)
  let m := ‖avg p f x‖
  have hk : Integrable k := p.integrable_normed
  have h2 : Integrable (fun t => k t * ‖f (x - t)‖ ^ 2) :=
    (p.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      p.continuous_normed hf.norm.integrable_sq.locallyIntegrable x).integrable
  have hm : m ≤ ∫ t, ‖k t • f (x - t)‖ :=
    norm_integral_le_integral_norm _
  have hi := integral_mono ((avgInt p hf x).norm.const_mul (2*m))
    (h2.add (hk.const_mul (m^2))) (fun t => by
      change 2*m * ‖k t • f (x-t)‖ ≤ k t * ‖f (x-t)‖^2 + m^2 * k t
      have ht : 0 ≤ k t := p.nonneg_normed t
      rw [norm_smul, Real.norm_of_nonneg ht]
      nlinarith only [mul_nonneg ht (sq_nonneg (m - ‖f (x-t)‖))])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add h2 (hk.const_mul _), integral_const_mul,
    show ∫ t, k t = 1 from p.integral_normed] at hi
  change m ^ 2 ≤ ∫ t, k t * ‖f (x - t)‖ ^ 2
  have hm' : 0 ≤ m := norm_nonneg _
  change 2*m * (∫ t, ‖k t • f (x - t)‖) ≤ _ at hi
  nlinarith only [hi, mul_le_mul_of_nonneg_left hm hm']

lemma energy (hf : MemLp f 2) (T a b : ℝ) (ha : 1/2 ≤ a) :
    (∫ x in Icc 0 T, ‖avg p f (a*x+b)‖^2) ≤ 2 * ∫ x, ‖f x‖^2 := by
  have ha' : 0 < a := by linarith
  let w := avg p (fun y => ‖f y‖ ^ 2)
  have hw : Integrable w :=
    p.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf.norm.integrable_sq
  have hw' : Integrable (fun x => w (a*x+b)) :=
    (hw.comp_add_right b).comp_mul_left' ha'.ne'
  have hpos : ∀ x, 0 ≤ w x := fun x => (sq_nonneg _).trans (avg_sq p hf x)
  have hwint : ∫ y, w y = ∫ x, ‖f x‖^2 := by
    unfold w avg
    rw [integral_convolution _ p.integrable_normed hf.norm.integrable_sq,
      p.integral_normed, lsmul_apply, one_smul]
  calc
    _ ≤ ∫ x in Icc 0 T, w (a*x+b) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hw'.integrableOn
        (ae_of_all _ fun _ => avg_sq p hf _)
    _ ≤ ∫ x, w (a*x+b) := setIntegral_le_integral hw' (ae_of_all _ fun _ => hpos _)
    _ = a⁻¹ * ∫ x, ‖f x‖^2 := by
      rw [Measure.integral_comp_mul_left (fun x => w (x+b)) a, integral_add_right_eq_self,
        abs_of_pos (inv_pos.mpr ha'), smul_eq_mul, hwint]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [inv_le_iff_one_le_mul₀ ha']; linarith)
      (integral_nonneg fun _ => sq_nonneg _)

omit [NormedSpace ℝ E] in
lemma three (x y z : E) :
    ‖x + y - z‖^2 ≤ 3 * (‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have h := (norm_sub_le (x+y) z).trans (add_le_add (norm_add_le x y) (le_refl ‖z‖))
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h', sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖y‖-‖z‖), sq_nonneg (‖x‖-‖z‖)]

lemma compare {g : ℝ → E} (hf : MemLp f 2) (hg : MemLp g 2) (gc : Continuous g)
    (T a b c : ℝ) (ha : 1/2 ≤ a) (hc : |c| ≤ 1) :
    (∫ x in Icc 0 T, ‖c • avg p f (a*x+b) - f x‖^2) ≤
      3 * (2 * (∫ x, ‖f x - g x‖^2) +
        (∫ x in Icc 0 T, ‖c • avg p g (a*x+b) - g x‖^2) + (∫ x, ‖f x - g x‖^2)) := by
  let A := fun x => avg p (f-g) (a*x+b)
  let B := fun x => c • avg p g (a*x+b) - g x
  have hA : Continuous A :=
    (smooth p (hf.sub hg)).continuous.comp (by fun_prop : Continuous fun x : ℝ => a*x+b)
  have hB : Continuous B :=
    (continuous_const.smul ((smooth p hg).continuous.comp
      (by fun_prop : Continuous fun x : ℝ => a*x+b))).sub gc
  have iA : IntegrableOn (fun x => ‖A x‖^2) (Icc 0 T) :=
    (hA.norm.pow 2).integrableOn_Icc
  have iB : IntegrableOn (fun x => ‖B x‖^2) (Icc 0 T) :=
    (hB.norm.pow 2).integrableOn_Icc
  have iC : Integrable (fun x => ‖f x - g x‖^2) := (hf.sub hg).norm.integrable_sq
  have hC := setIntegral_le_integral (s := Icc 0 T) iC (ae_of_all _ fun _ => sq_nonneg _)
  calc
    _ ≤ ∫ x in Icc 0 T, 3 * (‖A x‖^2 + ‖B x‖^2 + ‖f x - g x‖^2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((iA.add iB).add iC.integrableOn).const_mul 3) (ae_of_all _ fun x => ?_)
      change ‖c • avg p f (a*x+b) - f x‖^2 ≤ 3 * (‖A x‖^2 + ‖B x‖^2 + ‖f x - g x‖^2)
      have he : c • avg p f (a*x+b) - f x = c • A x + B x - (f x - g x) := by
        dsimp [A,B]
        rw [avg_sub p hf hg, smul_sub]
        abel
      have hn : ‖c • A x‖ ≤ ‖A x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hc
      rw [he]
      refine (three _ _ _).trans ?_
      gcongr
    _ ≤ _ := by
      have iAB : IntegrableOn (fun x => ‖A x‖^2 + ‖B x‖^2) (Icc 0 T) := iA.add iB
      rw [integral_const_mul, integral_add iAB iC.integrableOn, integral_add iA iB]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (energy p (hf.sub hg) T a b ha) le_rfl) hC) (by norm_num)

variable {P : ℕ → ContDiffBump (0 : ℝ)} {a b c : ℕ → ℝ}

section
variable [CompleteSpace E]

lemma continuous_limit (T : ℝ) (g : ℝ →ᵇ E) (hg : MemLp g 2)
    (hp : Tendsto (fun n => (P n).rOut) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 1)) (hc' : ∀ n, |c n| ≤ 1) :
    Tendsto (fun n => ∫ x in Icc 0 T, ‖c n • avg (P n) g (a n*x+b n) - g x‖^2)
      atTop (𝓝 0) := by
  have hcont (n : ℕ) : Continuous (fun x => ‖c n • avg (P n) g (a n*x+b n) - g x‖^2) :=
    ((continuous_const.smul ((smooth (P n) hg).continuous.comp
      (by fun_prop : Continuous fun x : ℝ => a n*x+b n))).sub g.continuous).norm.pow 2
  suffices Tendsto (fun n => ∫ x in Icc 0 T, ‖c n • avg (P n) g (a n*x+b n) - g x‖^2)
      atTop (𝓝 (∫ _x in Icc 0 T, (0 : ℝ))) by simpa using this
  refine tendsto_integral_of_dominated_convergence (fun _ => (‖g‖+‖g‖)^2)
    (fun n => (hcont n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    have hs : ‖avg (P n) g (a n*x+b n)‖ ≤ ‖g‖ := by
      rw [← dist_zero_right]
      exact dist_convolution_le (norm_nonneg _) (P n).support_normed_eq.subset
        (P n).nonneg_normed (P n).integral_normed hg.1
        (fun y _ => by rw [dist_zero_right]; exact g.norm_coe_le_norm y)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (g.norm_coe_le_norm x))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc' n)).trans hs
  · filter_upwards with x
    have hx : Tendsto (fun n => a n*x+b n) atTop (𝓝 x) := by
      simpa using (ha.mul (tendsto_const_nhds (x := x))).add hb
    have hv : Tendsto (fun n => avg (P n) g (a n*x+b n)) atTop (𝓝 (g x)) :=
      ContDiffBump.convolution_tendsto_right (g := fun _ => (g : ℝ → E)) hp
        (Eventually.of_forall fun _ => hg.1) ((g.continuous.tendsto x).comp tendsto_snd) hx
    simpa using (((hc.smul hv).sub (tendsto_const_nhds (x := g x))).norm.pow 2)

lemma small (T : ℝ) (hf : MemLp f 2)
    (hp : Tendsto (fun n => (P n).rOut) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 1)) (hc' : ∀ n, |c n| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in Icc 0 T, ‖c n • avg (P n) f (a n*x+b n) - f x‖^2) < ε := by
  have hf' : MemLp f (ENNReal.ofReal 2) := by norm_num; exact hf
  obtain ⟨g, hfg, hg⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) (show 0 < ε/20 by positivity)
  norm_num [Real.rpow_two] at hfg hg
  have hlim := continuous_limit T g hg hp ha hb hc hc'
  filter_upwards [ha.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hlim.eventually (Iio_mem_nhds (show 0 < ε/20 by positivity))] with n hn hn'
  refine lt_of_le_of_lt (compare (P n) hf hg g.continuous T _ _ _ (le_of_lt hn) (hc' n)) ?_
  change _ < ε / 20 at hn'
  linarith

end

open OMA.S_mo_130276_c2

variable {T : ℝ} {J : E →L[ℝ] (E →L[ℝ] ℝ)} {v : ℝ → (E →L[ℝ] ℝ)}

/- In the interior, differentiating the convolution in E agrees via J
with convolving the weak derivative in the dual space. -/
lemma weak_avg (h : InGraph T J f v) (y : ℝ) (hl : p.rOut < y) (hr : y+p.rOut < T) :
    J ((deriv (p.normed volume) ⋆[lsmul ℝ ℝ, volume] (Icc 0 T).indicator f) y) =
      avg p ((Icc 0 T).indicator v) y := by
  let k := p.normed (volume : Measure ℝ)
  let φ := k ∘ (fun t : ℝ => y-t)
  have hk : ContDiff ℝ ∞ k := p.contDiff_normed
  have hφ : ContDiff ℝ ∞ φ := hk.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport φ ⊆ Ioo 0 T := by
    intro t ht
    have ht' : y-t ∈ tsupport (p.normed (volume : Measure ℝ)) :=
      tsupport_comp_subset_preimage k (continuous_const.sub continuous_id) ht
    rw [p.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, abs_le] at ht'
    constructor <;> linarith
  have hφ' : deriv φ = fun t => -deriv k (y-t) := by
    funext t
    have hd : HasDerivAt (fun s : ℝ => y-s) (-1) t := (hasDerivAt_id' t).const_sub y
    simpa only [mul_neg, mul_one] using
      (((hk.differentiable (by simp)) (y-t)).hasDerivAt.comp t hd).deriv
  have hw := h.2.2 φ hφ hs
  rw [hφ'] at hw
  simp only [neg_smul, integral_neg, map_neg, neg_inj] at hw
  unfold avg
  rw [convolution_lsmul_swap, convolution_lsmul_swap,
    ← Set.indicator_smul _ (fun t => deriv (p.normed volume) (y-t)) f,
    ← Set.indicator_smul _ (fun t => p.normed volume (y-t)) v,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
  exact hw

lemma graph_deriv (h : InGraph T J f v) (a b x : ℝ)
    (hl : p.rOut < a*x+b) (hr : a*x+b+p.rOut < T) :
    J (deriv (fun t => avg p ((Icc 0 T).indicator f) (a*t+b)) x) =
      a • avg p ((Icc 0 T).indicator v) (a*x+b) := by
  have hu : MemLp ((Icc 0 T).indicator f) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Icc).2 h.1
  have hlin : HasDerivAt (fun t => a*t+b) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).add_const b
  have hd := (p.hasCompactSupport_normed (μ := volume)).hasDerivAt_convolution_left (lsmul ℝ ℝ)
    (p.contDiff_normed (n := 1)) (hu.locallyIntegrable (by norm_num)) (a*x+b)
  change J (deriv (avg p ((Icc 0 T).indicator f) ∘ (fun t => a*t+b)) x) = _
  unfold avg
  rw [(hd.scomp x hlin).deriv, map_smul, weak_avg p h _ hl hr]
  rfl

lemma shrink (hT : 0 < T) :
    ∃ (P : ℕ → ContDiffBump (0 : ℝ)) (a b : ℕ → ℝ),
      Tendsto (fun n => (P n).rOut) atTop (𝓝 0) ∧
      Tendsto a atTop (𝓝 1) ∧ Tendsto b atTop (𝓝 0) ∧ (∀ n, |a n| ≤ 1) ∧
      ∀ n, ∀ t ∈ Icc 0 T, (P n).rOut < a n*t+b n ∧ a n*t+b n+(P n).rOut < T := by
  -- Shrink [0,T] about its midpoint before evaluating each mollification.
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let a := fun n => 1 - d n
  let b := fun n => d n * T / 2
  have hd (n) : 0 < d n := by unfold d; positivity
  have ha (n) : 0 ≤ a n := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have ha' (n) : |a n| ≤ 1 := by
    rw [abs_of_nonneg (ha n)]
    exact sub_le_self _ (hd n).le
  have hb (n) : 0 < b n := div_pos (mul_pos (hd n) hT) (by norm_num)
  let P : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨b n / 4, b n / 2, by linarith [hb n], by linarith [hb n]⟩
  have td : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ta : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1:ℝ))).sub td
  have tb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (td.mul_const T).div_const 2
  have tp : Tendsto (fun n => (P n).rOut) atTop (𝓝 0) := by
    simpa [P] using tb.div_const 2
  refine ⟨P, a, b, tp, ta, tb, ha', ?_⟩
  intro n t ht
  have he : a n*T + 2*b n = T := by unfold a b; ring
  change b n/2 < a n*t+b n ∧ a n*t+b n+b n/2 < T
  constructor
  · linarith only [hb n, mul_nonneg (ha n) ht.1]
  · linarith only [he, hb n, mul_le_mul_of_nonneg_left ht.2 (ha n)]

def app (T : ℝ) (f : ℝ → E) (p : ContDiffBump (0 : ℝ)) (a b : ℝ) : ℝ → E :=
  avg p ((Icc 0 T).indicator f) ∘ (fun x => a*x+b)

def err (T : ℝ) (f g : ℝ → E) : ℝ := ∫ x in Icc 0 T, ‖g x - f x‖^2

lemma app_smooth (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (a b : ℝ) :
    ContDiff ℝ ∞ (app T f p a b) := by
  have hu : MemLp ((Icc 0 T).indicator f) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Icc).2 hf
  exact (smooth p hu).comp (by fun_prop : ContDiff ℝ ∞ (fun t => a*t+b))

lemma fit [CompleteSpace E] (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    {ε : ℝ} (he : 0 < ε) (P : ℕ → ContDiffBump (0 : ℝ)) (a b c : ℕ → ℝ)
    (tp : Tendsto (fun n => (P n).rOut) atTop (𝓝 0))
    (ta : Tendsto a atTop (𝓝 1)) (tb : Tendsto b atTop (𝓝 0))
    (tc : Tendsto c atTop (𝓝 1)) (hc : ∀ n, |c n| ≤ 1) :
    ∀ᶠ n in atTop, err T f (fun t => c n • app T f (P n) (a n) (b n) t) < ε := by
  have hu : MemLp ((Icc 0 T).indicator f) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Icc).2 hf
  filter_upwards [small T hu tp ta tb tc hc he] with n hn
  refine lt_of_eq_of_lt ?_ hn
  unfold err app
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  simp only [Function.comp_apply, indicator_of_mem ht]

lemma recover_deriv (h : InGraph T J f v) (a b : ℝ)
    (inside : ∀ t ∈ Icc 0 T, p.rOut < a*t+b ∧ a*t+b+p.rOut < T) :
    err T v (fun t => J (deriv (app T f p a b) t)) =
      err T v (fun t => a • app T v p a b t) := by
  unfold err app
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  obtain ⟨hl, hr⟩ := inside t ht
  exact congrArg (fun z => ‖z - v t‖^2) (graph_deriv p h a b t hl hr)

lemma approx [CompleteSpace E] {u : ℝ → E} (h : InGraph T J u v) {ε : ℝ} (hε : 0 < ε)
    (P : ℕ → ContDiffBump (0 : ℝ)) (a b : ℕ → ℝ)
    (tp : Tendsto (fun n => (P n).rOut) atTop (𝓝 0))
    (ta : Tendsto a atTop (𝓝 1)) (tb : Tendsto b atTop (𝓝 0))
    (ha' : ∀ n, |a n| ≤ 1)
    (inside : ∀ n, ∀ t ∈ Icc 0 T, (P n).rOut < a n*t+b n ∧ a n*t+b n+(P n).rOut < T) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧
      (∫ t in Icc 0 T, ‖F t - u t‖ ^ 2) +
      (∫ t in Icc 0 T, ‖J (deriv F t) - v t‖ ^ 2) < ε := by
  have eu := fit h.1 (half_pos hε) P a b (fun _ => 1) tp ta tb tendsto_const_nhds
    (fun _ => by norm_num)
  have ev := fit h.2.1 (half_pos hε) P a b a tp ta tb ta ha'
  obtain ⟨n, hun, hvn⟩ := (eu.and ev).exists
  simp only [one_smul] at hun
  refine ⟨app T u (P n) (a n) (b n), app_smooth (P n) h.1 _ _, ?_⟩
  have hd := lt_of_eq_of_lt (recover_deriv (P n) h (a n) (b n) (inside n)) hvn
  exact lt_of_lt_of_eq (add_lt_add hun hd) (add_halves ε)

end Density130276

theorem OMA.solution : type_of% @OMA.S_mo_130276_c2.main := by
  intro V _ _ _ J _ T hT u v h ε hε
  obtain ⟨P, a, b, tp, ta, tb, ha', inside⟩ := Density130276.shrink hT
  obtain ⟨f, hf, he⟩ := Density130276.approx h hε P a b tp ta tb ha' inside
  exact ⟨f, hf, (isClosed_tsupport (fun t : Icc (0 : ℝ) T => f t)).isCompact, he⟩
