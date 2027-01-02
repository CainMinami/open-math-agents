import OMAStatements.S_mo_431967_c2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Uniqueness for the double-exponential integral

Source: https://mathoverflow.net/questions/431967

Pair the positive part of the transform at x t with f(t).
Expand the outer exponential and keep its j = 1 term. Expanding the
inner exponential gives nonnegative multiples of squared moments. A
uniform bound forces every positive moment to vanish. Apply Weierstrass
approximation to t f(t), then test by smooth functions. For Banach-valued
functions apply each dual functional to a fixed test integral, avoiding
any uncountable union of exceptional sets. The negative part is handled
by dominated convergence. Two intervals of equal length show sharpness.
-/

open Real MeasureTheory Set Filter Topology OMA.S_mo_431967_c2

namespace OMA.P_mo_431967_c2

/-! ## Positivity on the product measure -/

lemma exp_pair {α : Type*} [MeasurableSpace α] {μ : Measure α} {v u : α → ℝ}
    (hv : Integrable v μ) (hu : Measurable u) {B : ℝ} (hB : ∀ᵐ x ∂μ, |u x| ≤ B) :
    HasSum (fun n : ℕ => (∫ x, v x * u x ^ n ∂μ) / n.factorial)
      (∫ x, v x * exp (u x) ∂μ) := by
  have s (z : ℝ) : HasSum (fun n : ℕ => z ^ n / n.factorial) (exp z) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  simp_rw [← integral_div]
  refine hasSum_integral_of_dominated_convergence
    (fun n x => |v x| * (B ^ n / n.factorial)) ?_ ?_ ?_ ?_ ?_
  · exact fun n => ((hv.aemeasurable.mul
      (hu.pow_const n).aemeasurable).div_const _).aestronglyMeasurable
  · intro n
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc]
    gcongr
  · exact Eventually.of_forall fun x => ((s B).mul_left |v x|).summable
  · exact (hv.abs.mul_const (exp B)).congr (Eventually.of_forall
      fun x => ((s B).mul_left |v x|).tsum_eq.symm)
  · exact Eventually.of_forall fun x => ((s (u x)).mul_left (v x)).congr_fun
      fun n => mul_div_assoc _ _ _

section

variable {μ : Measure ℝ} {f : ℝ → ℝ} {b : ℝ}

lemma product_bound (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ z ∂μ.prod μ, |x * z.1 * z.2| ≤ x * b * b := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hb] with z hz hw
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hx hz.1) hw.1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hx) hw.2 hw.1
    (mul_nonneg hx (hz.1.trans hz.2))

section

variable [SFinite μ]

lemma single_pair (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * (∫ s, f s * s ^ n ∂μ) ^ 2 / n.factorial ≤
      ∫ z, f z.1 * f z.2 * exp (x * z.1 * z.2) ∂μ.prod μ := by
  have s := exp_pair (hf.mul_prod hf) (u := fun z => x * z.1 * z.2)
    (by fun_prop) (product_bound hb hx)
  have g (k : ℕ) : (∫ z, f z.1 * f z.2 * (x * z.1 * z.2) ^ k ∂μ.prod μ) =
      x ^ k * (∫ s, f s * s ^ k ∂μ) ^ 2 := by
    rw [sq, ← integral_prod_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    ring
  simp_rw [g] at s
  exact (s.summable.le_tsum n (fun i _ => by positivity)).trans_eq s.tsum_eq

lemma double_pair (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * (∫ s, f s * s ^ n ∂μ) ^ 2 / n.factorial ≤
      ∫ z, f z.1 * f z.2 * exp (exp (x * z.1 * z.2)) ∂μ.prod μ := by
  have u : ∀ᵐ z ∂μ.prod μ, |exp (x * z.1 * z.2)| ≤ exp (x*b*b) :=
    (product_bound hb hx).mono fun z hz => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans hz)
  have s := exp_pair (hf.mul_prod hf) (u := fun z => exp (x * z.1 * z.2))
    (by fun_prop) u
  simp_rw [← exp_nat_mul, ← mul_assoc] at s
  have a (j : ℕ) (h : j ≠ 1) :
      0 ≤ (∫ z, f z.1 * f z.2 * exp ((j : ℝ) * x * z.1 * z.2) ∂μ.prod μ) / j.factorial := by
    apply div_nonneg _ (by positivity)
    exact le_trans (by positivity)
      (single_pair hf hb (show 0 ≤ j*x by positivity) n)
  simpa using (single_pair hf hb hx n).trans
    (by simpa using (s.summable.le_tsum 1 a).trans_eq s.tsum_eq)

theorem test_bound (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    {C : ℝ} (h : ∀ y : ℝ, 0 ≤ y → |∫ s, f s * exp (exp (y * s)) ∂μ| ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * (∫ s, f s * s ^ n ∂μ) ^ 2 / n.factorial ≤
      (∫ t, |f t| ∂μ) * C := by
  refine (double_pair hf hb hx n).trans ?_
  have hi : Integrable (fun z => f z.1 * f z.2 * exp (exp (x*z.1*z.2))) (μ.prod μ) := by
    apply (hf.mul_prod hf).mul_bdd (c := exp (exp (x*b*b))) (by fun_prop)
    filter_upwards [product_bound hb hx] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, exp_le_exp]
    exact (le_abs_self _).trans hz
  rw [integral_prod _ hi]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.abs.mul_const C) ?_
  filter_upwards [hb] with t ht
  simp only [mul_assoc (f t), integral_const_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h (x * t) (mul_nonneg hx ht.1)) (abs_nonneg _)

theorem moments_zero (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    {C : ℝ} (h : ∀ y : ℝ, 0 ≤ y → |∫ s, f s * exp (exp (y * s)) ∂μ| ≤ C)
    (n : ℕ) : (∫ s, f s * s ^ (n+1) ∂μ) = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := exists_gt (max 1 (((∫ t, |f t| ∂μ) * C * (n+1).factorial) /
    (∫ s, f s * s ^ (n+1) ∂μ) ^ 2))
  rw [max_lt_iff, div_lt_iff₀ (sq_pos_of_ne_zero hn)] at hx
  apply hx.2.not_ge
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hx.1.le (Nat.succ_ne_zero n))
    (sq_nonneg _)).trans ?_
  exact (div_le_iff₀ (by positivity)).mp
    (test_bound hf hb h (zero_le_one.trans hx.1.le) (n+1))

end

/-! ## Determination by the positive moments -/

lemma weighted (hf : Integrable f μ) {a : ℝ} (hb : ∀ᵐ s ∂μ, s ∈ Icc a b)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun s => g s * f s) μ := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hg.continuousOn
  exact hf.bdd_mul hg.aestronglyMeasurable (hb.mono fun s hs => hA s hs)

lemma poly_zero (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    (hm : ∀ n : ℕ, (∫ t, t ^ n * f t ∂μ) = 0) (p : Polynomial ℝ) :
    (∫ t, p.eval t * f t ∂μ) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add, add_mul]
    rw [integral_add (weighted hf hb p.continuous) (weighted hf hb q.continuous), hp, hq, add_zero]
  | monomial n a =>
    simp [Polynomial.eval_monomial, mul_assoc, integral_const_mul, hm]

lemma moment_unique (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc 0 b)
    (hm : ∀ n : ℕ, (∫ t, t ^ n * f t ∂μ) = 0) : ∀ᵐ t ∂μ, f t = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg _
  simp only [smul_eq_mul]
  have hl : Tendsto (fun ε : ℝ => ε * (∫ x, |f x| ∂μ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (∫ x, |f x| ∂μ))
  refine norm_le_zero_iff.mp (ge_of_tendsto hl ?_)
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 b g hg.continuous.continuousOn ε he
  have hi : ∀ᵐ t ∂μ, ‖p.eval t * f t - g t * f t‖ ≤ ε * |f t| := by
    filter_upwards [hb] with t ht
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp t ht).le (abs_nonneg _)
  simpa only [integral_sub (weighted hf hb p.continuous) (weighted hf hb hg.continuous),
    poly_zero hf hb hm, zero_sub, norm_neg, integral_const_mul] using
    norm_integral_le_of_norm_le (hf.abs.const_mul ε) hi

variable [SFinite μ]

theorem bounded_unique (hf : Integrable f μ) (hb : ∀ᵐ s ∂μ, s ∈ Ioc 0 b)
    {C : ℝ} (h : ∀ y : ℝ, 0 ≤ y → |∫ s, f s * exp (exp (y * s)) ∂μ| ≤ C) :
    ∀ᵐ t ∂μ, f t = 0 := by
  have hB : ∀ᵐ s ∂μ, s ∈ Icc 0 b := hb.mono fun _ hs => Ioc_subset_Icc_self hs
  have hm : ∀ n : ℕ, (∫ t, t ^ n * (t * f t) ∂μ) = 0 := by
    intro n
    rw [← moments_zero hf hB h n]
    simp_rw [pow_succ, mul_comm (f _), mul_assoc]
  filter_upwards [hb, moment_unique (weighted hf hB continuous_id) hB hm] with t ht hzero
  exact (mul_eq_zero.mp hzero).resolve_left ht.1.ne'

end

/-! ## Banach values and the two half intervals -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {g : ℝ → E} {a b : ℝ}

lemma weighted_smul (hg : Integrable g μ) (hb : ∀ᵐ s ∂μ, s ∈ Icc a b)
    {u : ℝ → ℝ} (hu : Continuous u) : Integrable (fun s => u s • g s) μ := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hu.continuousOn
  exact hg.bdd_smul A hu.aestronglyMeasurable (hb.mono fun s hs => hA s hs)

lemma negative_limit (hg : IntegrableOn g (Ioc a 0)) :
    Tendsto (transform a 0 g) atTop (𝓝 (∫ s in Ioc a 0, g s)) := by
  have hi : IntegrableOn g (Ioo a 0) := hg.mono_set Ioo_subset_Ioc_self
  unfold transform
  simp only [integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => exp 1 * ‖g s‖) ?_ ?_
    (hi.integrable.norm.const_mul _) ?_
  · exact Eventually.of_forall fun x => (show Continuous (fun t : ℝ => exp (exp (x * t))) by
      fun_prop).aestronglyMeasurable.smul hi.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hx hs.2.le))) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simpa only [Function.comp_def, id_eq, exp_zero, one_smul] using
    (tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hs.2)).rexp.smul_const (g s)

lemma finite_bound (hg : IntegrableOn g (Ioc a b)) (hb : 0 < b)
    {L : E} (h : Tendsto (transform a b g) atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ‖transform a b g x‖ ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
  refine ⟨max (‖L‖ + 1) (∫ s in Ioc a b, exp (exp (T * b)) * ‖g s‖), fun x hx => ?_⟩
  rcases le_total T x with ht | ht
  · exact le_max_of_le_left (hT x ht).le
  refine le_max_of_le_right (norm_integral_le_of_norm_le (hg.integrable.norm.const_mul _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hs.2 hx).trans (mul_le_mul_of_nonneg_right ht hb.le))))
    (norm_nonneg _)

lemma split (hg : IntegrableOn g (Ioc a b)) (hb : 0 < b) (x : ℝ) :
    transform a b g x = transform a 0 g x + transform (max a 0) b g x := by
  have hi : IntegrableOn (fun s => exp (exp (x * s)) • g s) (Ioc a b) :=
    weighted_smul hg.integrable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht)
      (by fun_prop)
  have hu : Ioc a 0 ∪ Ioc (max a 0) b = Ioc a b := by
    ext s
    grind [max_lt_iff]
  have hd : Disjoint (Ioc a 0) (Ioc (max a 0) b) :=
    disjoint_left.mpr fun _ hs ht => (lt_of_le_of_lt (le_max_right _ _) ht.1).not_ge hs.2
  simpa only [hu, transform] using setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right hb.le)) (hi.mono_set (Ioc_subset_Ioc_left (le_max_left _ _)))

variable [CompleteSpace E]

theorem bounded_vector [SFinite μ] (hg : Integrable g μ) (hb : ∀ᵐ s ∂μ, s ∈ Ioc 0 b)
    {C : ℝ} (h : ∀ y : ℝ, 0 ≤ y → ‖∫ s, exp (exp (y * s)) • g s ∂μ‖ ≤ C) :
    ∀ᵐ s ∂μ, g s = 0 := by
  have hB : ∀ᵐ s ∂μ, s ∈ Icc 0 b := hb.mono fun _ hs => Ioc_subset_Icc_self hs
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
  intro u hu _
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro L
  rw [← L.integral_comp_comm (weighted_smul hg hB hu.continuous)]
  have hL : ∀ᵐ s ∂μ, L (g s) = 0 := by
    apply bounded_unique (L.integrable_comp hg) hb (C := ‖L‖ * C)
    intro y hy
    have hI := weighted_smul hg hB (u := fun s => exp (exp (y * s))) (by fun_prop)
    have hh := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg L))
    simpa only [← L.integral_comp_comm hI, map_smul, smul_eq_mul, Real.norm_eq_abs,
      mul_comm (L _)] using hh
  exact integral_eq_zero_of_ae (hL.mono fun s hs => by simp [hs])

theorem classify (hg : IntegrableOn g (Ioc a b)) (hb : 0 < b) (L : E) :
    Tendsto (transform a b g) atTop (𝓝 L) ↔
      (∀ᵐ s ∂volume.restrict (Ioc (max a 0) b), g s = 0) ∧ L = ∫ s in Ioc a 0, g s := by
  have hn := negative_limit (hg.mono_set (Ioc_subset_Ioc_right hb.le))
  have rev (hz : ∀ᵐ s ∂volume.restrict (Ioc (max a 0) b), g s = 0) :
      transform a b g = transform a 0 g := by
    funext x
    rw [split hg hb, add_eq_left]
    exact integral_eq_zero_of_ae (hz.mono fun s hs => by simp [hs])
  refine ⟨fun h => ?_, fun z => by rw [rev z.1, z.2]; exact hn⟩
  have hp : Tendsto (transform (max a 0) b g) atTop (𝓝 (L - ∫ s in Ioc a 0, g s)) := by
    refine (h.sub hn).congr fun x => ?_
    rw [split hg hb, add_sub_cancel_left]
  have hi : IntegrableOn g (Ioc (max a 0) b) := hg.mono_set (Ioc_subset_Ioc_left (le_max_left _ _))
  obtain ⟨C,hC⟩ := finite_bound hi hb hp
  have hz := bounded_vector hi.integrable (b := b)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Ioc_left (le_max_right _ _) hs) hC
  exact ⟨hz, tendsto_nhds_unique h (by rwa [rev hz])⟩

end

/-! ## Exact threshold for uniqueness -/

theorem threshold {a b : ℝ} (hb : 0 < b) :
    (∀ f : ℝ → ℝ, IntegrableOn f (Ioc a b) → Tendsto (transform a b f) atTop (𝓝 0) →
      ∀ᵐ s ∂volume.restrict (Ioc a b), f s = 0) ↔ 0 ≤ a := by
  refine ⟨fun h => ?_, fun ha f hf h => by simpa only [max_eq_left ha] using
    ((classify hf hb 0).mp h).1⟩
  by_contra! ha
  let f := fun s => (Ioc a (a/2)).indicator (fun _ => (1:ℝ)) s -
    (Ioc (a/2) 0).indicator (fun _ => (1:ℝ)) s
  have hi (x y : ℝ) : Integrable ((Ioc x y).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hf : Integrable f := (hi a (a/2)).sub (hi (a/2) 0)
  have hm : a < a/2 ∧ a/2 < 0 := by constructor <;> linarith
  have hp : ∀ᵐ s ∂volume.restrict (Ioc (max a 0) b), f s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [f, indicator_of_notMem (show s ∉ Ioc a (a/2) by grind [max_lt_iff]),
      indicator_of_notMem (show s ∉ Ioc (a/2) 0 by grind [max_lt_iff])]
  have he : (∫ s in Ioc a 0, f s) = 0 := by
    unfold f
    rw [integral_sub (hi a (a/2)).integrableOn (hi (a/2) 0).integrableOn,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
    simp only [Ioc_inter_Ioc, max_self, min_self, min_eq_right hm.2.le, max_eq_right hm.1.le,
      setIntegral_const, volume_real_Ioc, smul_eq_mul, mul_one,
      max_eq_left (sub_nonneg.mpr hm.1.le), max_eq_left (sub_nonneg.mpr hm.2.le)]
    ring
  have hz := h f hf.integrableOn ((classify hf.integrableOn hb 0).mpr ⟨hp,he.symm⟩)
  have : (ae (volume.restrict (Ioc a (a/2)))).NeBot :=
    ae_restrict_neBot.mpr (by rw [volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hm.1)).ne')
  obtain ⟨s,hs,hz'⟩ := ((ae_restrict_mem measurableSet_Ioc).and
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right (hm.2.trans hb).le) hz)).exists
  simp [f, indicator_of_mem hs, indicator_of_notMem (show s ∉ Ioc (a/2) 0 from
    fun hh => hh.1.not_ge hs.2)] at hz'

theorem full : ∀ a b : ℝ, a < b → 0 < b →
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
      IntegrableOn f (Ioc a b) → ∀ L : E, Tendsto (transform a b f) atTop (𝓝 L) ↔
        (∀ᵐ t ∂volume.restrict (Ioc (max a 0) b), f t = 0) ∧ L = ∫ t in Ioc a 0, f t) ∧
    ((∀ f : ℝ → ℝ, IntegrableOn f (Ioc a b) → Tendsto (transform a b f) atTop (𝓝 0) →
      ∀ᵐ t ∂volume.restrict (Ioc a b), f t = 0) ↔ 0 ≤ a) := by
  exact fun _ _ _ hb => ⟨fun _ _ _ _ _ hf L => classify hf hb L, threshold hb⟩

end OMA.P_mo_431967_c2

theorem OMA.solution : type_of% @OMA.S_mo_431967_c2.main :=
  OMA.P_mo_431967_c2.full
