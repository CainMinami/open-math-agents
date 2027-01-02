import OMAStatements.S_mo_307230_c3

noncomputable section
open MeasureTheory Set Filter OMA.S_mo_307230_c3
open scoped ENNReal RealInnerProductSpace Topology
namespace OMA.P_mo_307230_c3

def p : ℝ := 3 / 2
abbrev D : Set ℝ := Ioo 0 4
abbrev A : Set ℝ := Ioo 2 4

def clip (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Ioo a b).indicator f

lemma clip_mem (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp (clip a b f) q volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  exact (memLp_indicator_iff_restrict measurableSet_Ioo).2 (.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hC x (Ioo_subset_Icc_self hx)))

lemma capacity_empty : capacity p (∅ : Set ℝ) = 0 :=
  nonpos_iff_eq_zero.1 <| iInf₂_le_of_le ∅ isOpen_empty <| iInf_le_of_le Subset.rfl <|
    iInf₂_le_of_le 0 0 <| iInf₂_le_of_le ⟨.zero, .zero, by simp⟩ (by simp) (by norm_num [p])

/- Integration by parts identifies the weak derivative of the zero extension. -/
lemma clip_trace {a b : ℝ} (hab : a < b) {f d : ℝ → ℝ}
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : f a = 0) (hb : f b = 0) :
    ZeroTrace p (Ioo a b) (clip a b f) (clip a b d) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hzero (g : ℝ → ℝ) (x : ℝ) (hx : x ∉ Ioo a b) : clip a b g x = 0 := indicator_of_notMem hx g
  refine ⟨⟨clip_mem a b hfc _, clip_mem a b hd _, fun φ hφ _ e => ?_⟩, fun ε hε => ?_, ?_,
    .of_forall (hzero f), .of_forall (hzero d)⟩
  · have := hφ.continuous
    have := hφ.continuous_deriv (by simp)
    have key (k l : ℝ → ℝ) : (∫ x, clip a b k x * l x) = ∫ x in a..b, k x * l x := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      simp only [clip, indicator_mul_left]
    simp only [Real.inner_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_assoc, key]
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hfc.continuousOn
      (v := fun x => e * φ x) (by fun_prop) (fun x _ => hf x)
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt.const_mul e)
      (hd.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [ha, hb]
  · exact ⟨∅, isOpen_empty, capacity_empty ▸ hε,
      (continuous_indicator (by simp [frontier_Ioo hab, ha, hb]) hfc.continuousOn).continuousOn⟩
  · rw [show {x | x ∉ Ioo a b ∧ clip a b f x ≠ 0} = ∅ from
      eq_empty_of_forall_notMem fun x h => h.2 (hzero f x h.1)]
    exact capacity_empty

/- A cutoff lets us test weak derivatives against affine functions on the support. -/
lemma affine_test {B : Set ℝ} (hB : B ⊆ D)
    {z Z : ℝ → ℝ} (hz : ZeroTrace p B z Z) (m c : ℝ) :
    (∫ x, m * z x) = -(∫ x, Z x * (m * x + c)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun x => χ x * (m * x + c)
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := χ.contDiff.mul (by fun_prop)
  have hl : ∀ x ∈ B, φ =ᶠ[𝓝 x] fun y => m * y + c := fun x hx => by
    have : x ∈ Metric.ball (0 : ℝ) 5 :=
      mem_ball_zero_iff.2 (abs_lt.2 ⟨by linarith [(hB hx).1], by linarith [(hB hx).2]⟩)
    filter_upwards [Metric.isOpen_ball.mem_nhds this] with y hy
    simp [φ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have he := hz.1.2.2 φ hφ χ.hasCompactSupport.mul_right 1
  simp only [fderiv_apply_one_eq_deriv, Real.inner_apply, mul_one] at he
  have h₁ : (fun x => z x * deriv φ x) =ᵐ[volume] fun x => m * z x := by
    filter_upwards [hz.2.2.2.1] with x hx
    by_cases h : x ∈ B
    · simp [(hl x h).deriv_eq, mul_comm]
    · simp [hx h]
  have h₂ : (fun x => Z x * φ x) =ᵐ[volume] fun x => Z x * (m * x + c) := by
    filter_upwards [hz.2.2.2.2] with x hx
    by_cases h : x ∈ B
    · rw [(hl x h).self_of_nhds]
    · simp [hx h]
  rwa [integral_congr_ae h₁, integral_congr_ae h₂] at he

lemma integral_grad_zero {z Z : ℝ → ℝ} (hz : ZeroTrace p A z Z) : (∫ x, Z x) = 0 := by
  simpa using (affine_test (Ioo_subset_Ioo_left (by norm_num)) hz 0 1).symm

lemma gradient_integrable {z Z : ℝ → ℝ} (hz : ZeroTrace p A z Z) : Integrable Z :=
  IntegrableOn.integrable_of_ae_notMem_eq_zero
    ((hz.1.2.1.restrict A).integrable (ENNReal.one_le_ofReal.2 (by norm_num [p]))) hz.2.2.2.2

def torsion (c R x : ℝ) : ℝ := (R ^ 3 - |c - x| ^ 3) / 3
def torsionGrad (c x : ℝ) : ℝ := |c - x| * (c - x)
def candidate (x : ℝ) : ℝ := (4 * (x - 2) - (x - 2) ^ 3) / 3
def candidateGrad (x : ℝ) : ℝ := 4 / 3 - (x - 2) ^ 2

def u : ℝ → ℝ := clip 0 4 (torsion 2 2)
def U : ℝ → ℝ := clip 0 4 (torsionGrad 2)
def v : ℝ → ℝ := clip 2 4 candidate
def V : ℝ → ℝ := clip 2 4 candidateGrad
def g : ℝ → ℝ := clip 0 4 (fun x => 2 - x)

lemma torsion_deriv (c R x : ℝ) : HasDerivAt (torsion c R) (torsionGrad c x) x := by
  have h := (hasDerivAt_abs_rpow (c - x) (p := 3) (by norm_num)).comp x
    ((hasDerivAt_id' x).const_sub c)
  simp only [Function.comp_def, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, Real.rpow_ofNat] at h
  exact ((h.const_sub (R ^ 3)).div_const 3).congr_deriv (by simp [torsionGrad]; ring)

lemma candidate_deriv (x : ℝ) : HasDerivAt candidate (candidateGrad x) x := by
  have h := (hasDerivAt_id' x).sub_const 2
  exact (((h.const_mul 4).sub (h.pow 3)).div_const 3).congr_deriv (by simp [candidateGrad]; ring)

lemma trace_u : ZeroTrace p D u U :=
  clip_trace (by norm_num) (by unfold torsionGrad; fun_prop) (torsion_deriv 2 2)
    (by norm_num [torsion]) (by norm_num [torsion])

lemma trace_v : ZeroTrace p A v V :=
  clip_trace (by norm_num) (by unfold candidateGrad; fun_prop) candidate_deriv
    (by norm_num [candidate]) (by norm_num [candidate])

lemma flux_sqrt (x : ℝ) : flux p x = √x - √(-x) := by
  rw [flux, show p - 2 = -(1 / 2) by norm_num [p], Real.norm_eq_abs, Real.rpow_neg (abs_nonneg x),
    ← Real.sqrt_eq_rpow, smul_eq_mul, inv_mul_eq_div]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, Real.div_sqrt, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h), sub_zero]
  · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, zero_sub, eq_comm, neg_eq_iff_eq_neg,
      ← neg_div, Real.div_sqrt]

lemma flux_cont : Continuous (flux p : ℝ → ℝ) := by
  rw [funext flux_sqrt]; fun_prop

lemma flux_strict : StrictMono (flux p : ℝ → ℝ) := fun x y h => by
  rw [flux_sqrt, flux_sqrt]
  rcases le_or_gt 0 x with hx | hx
  · linarith [Real.sqrt_lt_sqrt hx h, Real.sqrt_le_sqrt (neg_le_neg h.le)]
  · linarith [Real.sqrt_le_sqrt h.le,
      (Real.sqrt_lt_sqrt_iff_of_pos (neg_pos.2 hx)).2 (neg_lt_neg h)]

lemma flux_torsion (c x : ℝ) : flux p (torsionGrad c x) = c - x := by
  rw [flux_sqrt, torsionGrad]
  generalize c - x = t
  rcases le_total 0 t with h | h
  · simp [abs_of_nonneg h, h, Real.sqrt_eq_zero_of_nonpos, mul_self_nonneg]
  · simp [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos, mul_self_nonneg,
      Real.sqrt_mul_self_eq_abs]

lemma flux_U (x : ℝ) : flux p (U x) = g x := by
  by_cases h : x ∈ D
  · simp [U, g, clip, h, flux_torsion]
  · simp [U, g, clip, h, flux]

lemma solves : WeakSolution p D g u U := ⟨trace_u, fun _ _ _ => by simp_rw [flux_U]⟩

lemma one : IsOne p D g := fun z Z hz => by
  have he := affine_test subset_rfl hz (-1) 2
  simp only [neg_one_mul, integral_neg, neg_inj] at he
  rw [he]
  refine integral_congr_ae ?_
  filter_upwards [hz.2.2.2.2] with x hx
  by_cases h : x ∈ D
  · simp only [Real.inner_apply, g, clip, indicator_of_mem h]; ring
  · simp [hx h]

/- Young's inequality gives the tangent line of the energy at the constant residual. -/
lemma tangent (x : ℝ) : ‖-(4 / 3 : ℝ)‖ ^ p - p * √(4 / 3) * (x + 4 / 3) ≤ ‖x‖ ^ p := by
  have h := Real.young_inequality_of_nonneg (abs_nonneg x) (4 / 3 : ℝ).sqrt_nonneg
    (Real.holderConjugate_iff.2 ⟨show 1 < p by norm_num [p], show p⁻¹ + 3⁻¹ = 1 by norm_num [p]⟩)
  have e : (4 / 3 : ℝ) ^ p = 4 / 3 * √(4 / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num [p]
  rw [Real.rpow_ofNat, pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)] at h
  rw [norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3), e, Real.norm_eq_abs]
  have := mul_nonneg (4 / 3 : ℝ).sqrt_nonneg (neg_le_iff_add_nonneg'.1 (neg_le_abs x))
  unfold p at h ⊢
  linarith

lemma energy_integrable {W : ℝ → ℝ} (hW : MemLp W (ENNReal.ofReal p) volume) :
    Integrable (fun x => ‖U x - W x‖ ^ p) := by
  have hi := (trace_u.1.2.1.sub hW).integrable_norm_rpow (by norm_num [p]) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal (by norm_num [p])] at hi

/- The residual is constant on the smaller interval. The integrated tangent term
vanishes because both competitor gradients have zero integral. -/
lemma nearest : IsProjection p A U v V := by
  refine ⟨trace_v, fun w W hw => ?_⟩
  have iV := gradient_integrable trace_v
  have iW := gradient_integrable hw
  have hv := energy_integrable trace_v.1.2.1
  have hl : Integrable (fun x => -(p * √(4 / 3)) * (V x - W x)) := (iV.sub iW).const_mul _
  calc
    _ = ∫ x, ‖U x - V x‖ ^ p + -(p * √(4 / 3)) * (V x - W x) := by
      rw [integral_add hv hl, integral_const_mul, integral_sub iV iW, integral_grad_zero trace_v,
        integral_grad_zero hw, sub_self, mul_zero, add_zero]
    _ ≤ _ := by
      refine integral_mono_ae (hv.add hl) (energy_integrable hw.1.2.1) ?_
      filter_upwards [trace_v.2.2.2.2, hw.2.2.2.2] with x hx hy
      by_cases h : x ∈ A
      · have hD : x ∈ D := Ioo_subset_Ioo_left (show (0 : ℝ) ≤ 2 by norm_num) h
        rw [show V x = U x + 4 / 3 by
          simp only [U, V, clip, indicator_of_mem h, indicator_of_mem hD, candidateGrad, torsionGrad,
            abs_of_nonpos (show 2 - x ≤ 0 by linarith [h.1])]
          ring, sub_add_cancel_left]
        linarith [tangent (U x - W x)]
      · simp [hx h, hy h]

def dZ (x : ℝ) : ℝ := candidateGrad x - torsionGrad 3 x

/- Compare the projected gradient with the torsion gradient on the smaller interval.
Their difference gives a test whose flux pairing is strictly positive. -/
lemma fails : ¬ WeakSolution p A g v V := fun h => by
  have hc : Continuous dZ := by unfold dZ candidateGrad torsionGrad; fun_prop
  have hg : Continuous fun x => flux p (candidateGrad x) * dZ x :=
    (flux_cont.comp (by unfold candidateGrad; fun_prop)).mul hc
  have hl : Continuous fun x => (3 - x) * dZ x := by fun_prop
  have ht : ZeroTrace p A (clip 2 4 fun x => candidate x - torsion 3 1 x) (clip 2 4 dZ) :=
    clip_trace (by norm_num) hc (fun x => (candidate_deriv x).sub (torsion_deriv 3 1 x))
      (by norm_num [candidate, torsion]) (by norm_num [candidate, torsion])
  have h24 : (2 : ℝ) ≤ 4 := by norm_num
  have key (H K : ℝ → ℝ) (hK : ∀ x ∈ A, H x = K x) :
      (∫ x, H x * clip 2 4 dZ x) = ∫ x in (2 : ℝ)..4, K x * dZ x := by
    simp only [clip, ← indicator_mul_right, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le h24, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [hK x hx]
  have h0 := (key 1 1 fun _ _ => rfl).symm
  simp only [Pi.one_apply, one_mul, integral_grad_zero ht] at h0
  have hh := h.2 _ _ ht
  simp only [Real.inner_apply] at hh
  rw [key _ (fun x => flux p (candidateGrad x)) (fun x hx => by simp [V, clip, hx]),
    key _ (fun x => 3 - x - 1) (fun x hx => by
      simp only [g, clip, indicator_of_mem (Ioo_subset_Ioo_left (show (0 : ℝ) ≤ 2 by norm_num) hx)]
      ring)] at hh
  simp only [sub_one_mul] at hh
  rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h0,
    sub_zero] at hh
  have h52 : torsionGrad 3 (5 / 2) < candidateGrad (5 / 2) := by norm_num [torsionGrad, candidateGrad]
  refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) hl.continuousOn hg.continuousOn (fun x _ => ?_)
    ⟨5 / 2, by norm_num, ?_⟩).ne' hh
  · rw [← flux_torsion 3 x, dZ]
    rcases le_total (torsionGrad 3 x) (candidateGrad x) with hx | hx <;>
      nlinarith [flux_strict.monotone hx]
  · rw [← flux_torsion 3]
    exact mul_lt_mul_of_pos_right (flux_strict h52) (sub_pos.2 h52)

lemma refute (q : Prop) : ¬ Preserves q := fun h =>
  fails <| h ℝ D A isOpen_Ioo (Metric.isBounded_Ioo _ _) (Ioo_subset_Ioo_left (by norm_num)) p
    (by norm_num [p]) (.inl isOpen_Ioo) g u v U V (clip_mem _ _ (by fun_prop) _) (fun _ => one)
    solves nearest

end OMA.P_mo_307230_c3

theorem OMA.solution : type_of% @OMA.S_mo_307230_c3.main :=
  ⟨OMA.P_mo_307230_c3.refute False, OMA.P_mo_307230_c3.refute True⟩
end
