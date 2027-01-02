import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The upper index bound after cyclotomic base change

Let E be the compositum with a disjoint cyclotomic field. Let F be the
fixed field of the automorphism with components g and a. Take the image
of ideals of F under the given ray map composed with relative norm,
paired with absolute norm modulo m.

A prime of F below a prime of absolute degree one in E has trivial
image, up to finitely many exclusions. Counting these primes with the
pole of the Dedekind zeta function gives a lower bound. Character
orthogonality gives an upper bound since each nonprincipal Hecke series
is bounded at one. Together they bound the size of the image by [E:F].

To show membership, lift a prime to E and compare two maps into its
residue field. One is the specified power of the automorphism followed
by reduction. The other raises residues to the power given by the norm
of the prime downstairs. They agree on the original integers and on the
cyclotomic generator. A finite Fourier sum over the conjugates proves
equality on all the integers of E. Restricting to F gives a prime of
relative degree one and hence the desired norm.
-/

namespace WeberIndex

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

/-- Analytic continuation of a regularised ideal series. A principal
character may have a pole before regularisation. For a nonprincipal
character the regularised series vanishes at 1. -/
def Regularised : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ →
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0) →
      (∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), IsCoprime I f → χ I ^ n = 1) →
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        χ (Ideal.span {α}) = 1) →
      (∀ s : ℝ, 1 < s →
        Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s))) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        ((∃ I : Ideal (𝓞 K), I ≠ 0 ∧ IsCoprime I f ∧ χ I ≠ 1) → F 1 = 0) ∧
        ∀ s : ℝ, 1 < s → F s = ((s : ℂ) - 1) *
          ∑' I : (Ideal (𝓞 K))⁰, χ I.1 * (((Ideal.absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ)

/-- Absolute convergence of the norm series and the Euler product
identity for a bounded multiplicative function on ideals. -/
def EulerProduct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ s : ℝ, 1 < s →
      Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s))) ∧
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I, ‖χ I‖ ≤ 1) → ∀ s : ℝ, 1 < s → ∃ E : ℂ,
        HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
          1 - χ P.1 * (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧
        (∑' I : (Ideal (𝓞 K))⁰, χ I.1 * (((Ideal.absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ)) * E = 1

namespace Smoothing

open MeasureTheory Set Asymptotics
open scoped ContDiff

/-! ## Analytic continuation by local quotients -/

lemma ms_identity (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ x : ℝ, 1 < x → F x = G x) : F = G := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (1 : ℝ)) (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro x hx
    change (x : ℂ) ≠ ((1 : ℝ) : ℂ)
    exact fun he => (show (1 : ℝ) < x from hx).ne' (Complex.ofReal_injective he)
  refine AnalyticOnNhd.eq_of_frequently_eq
    (hF.differentiableOn.analyticOnNhd isOpen_univ)
    (hG.differentiableOn.analyticOnNhd isOpen_univ) (ht.frequently ?_)
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, F x = G x :=
    eventually_mem_nhdsWithin.mono fun x hx => h x hx
  exact he.frequently

lemma ms_glue (S : ℝ → ℂ)
    (h : ∀ z : ℂ, ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      G z ≠ 0 ∧ ∀ x : ℝ, 1 < x → F x = G x * S x) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ x : ℝ, 1 < x → T x = S x := by
  choose F G H using h
  have hF (z : ℂ) : Differentiable ℂ (F z) := (H z).1
  have hG (z : ℂ) : Differentiable ℂ (G z) := (H z).2.1
  have hn (z : ℂ) : G z z ≠ 0 := (H z).2.2.1
  have he (z : ℂ) (x : ℝ) (hx : 1 < x) : F z x = G z x * S x := (H z).2.2.2 x hx
  have hpair (w z : ℂ) : F w * G z = F z * G w := by
    refine ms_identity _ _ ((hF w).mul (hG z)) ((hF z).mul (hG w)) ?_
    intro x hx
    rw [Pi.mul_apply, Pi.mul_apply, he w x hx, he z x hx]
    ring
  refine ⟨fun z => F z z / G z z, ?_, ?_⟩
  · intro z
    refine ((hF z z).div (hG z z) (hn z)).congr_of_eventuallyEq ?_
    filter_upwards [(hG z).continuous.continuousAt.eventually_ne (hn z)] with w hw
    change F w w / G w w = F z w / G z w
    exact (div_eq_div_iff (hn w) hw).mpr (congrFun (hpair w z) w)
  · intro x hx
    change F x x / G x x = S x
    rw [he x x hx, mul_div_cancel_left₀ _ (hn x)]

lemma ms_bump (z : ℂ) :
    ∃ B : ℝ → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      tsupport B ⊆ Set.Ioo (0 : ℝ) 1 ∧ mellin B z ≠ 0 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g := fun t : ℝ => (t : ℂ) ^ (1 - z)
  let B := fun t : ℝ => b t • g t
  have hb : tsupport b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Ioo (by norm_num [b]) (by norm_num [b])
  have hB : ContDiff ℝ ∞ B := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht : t ∈ tsupport b
    · have ha : AnalyticAt ℂ (fun w : ℂ => w ^ (1 - z)) (t : ℂ) :=
        analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr (hb ht).1)
      have hc : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ (1 - z)) (t : ℂ) :=
        ha.contDiffAt.restrict_scalars ℝ
      have he : ContDiffAt ℝ ∞ ((↑) : ℝ → ℂ) t := Complex.ofRealCLM.contDiff.contDiffAt
      have hg : ContDiffAt ℝ ∞ g t := hc.comp t he
      exact b.contDiffAt.smul hg
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with x hx
      change b x = 0 at hx
      change b x • g x = 0
      rw [hx, zero_smul]
  have hk : HasCompactSupport B := b.hasCompactSupport.smul_right (f' := g)
  refine ⟨B, hB, hk, (tsupport_smul_subset_left b g).trans hb, ?_⟩
  have hi : (∫ t in Set.Ioi (0 : ℝ), b t) = ∫ t, b t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => ht (hb h).1
  have hm : mellin B z = Complex.ofReal (∫ t, b t) := by
    unfold mellin
    calc
      _ = ∫ t in Set.Ioi (0 : ℝ), (b t : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        change (t : ℂ) ^ (z - 1) * ((b t : ℂ) * (t : ℂ) ^ (1 - z)) = (b t : ℂ)
        have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        rw [mul_left_comm, ← Complex.cpow_add _ _ h0, show z - 1 + (1 - z) = 0 by ring,
          Complex.cpow_zero, mul_one]
      _ = Complex.ofReal (∫ t, b t) := by rw [integral_complex_ofReal, hi]
  rw [hm]
  exact Complex.ofReal_ne_zero.mpr (b.integral_pos (μ := volume)).ne'

private lemma ms_integrable_series {ι : Type} [Countable ι] {μ : Measure ℝ}
    {F : ι → ℝ → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (h : Summable (fun i => ∫ t, ‖F i t‖ ∂μ)) :
    Integrable (fun t => ∑' i, F i t) μ := by
  refine ⟨(AEMeasurable.tsum (fun i => (hF i).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (fun t =>
    enorm_tsum_le_tsum_enorm (f := fun i => F i t))) ?_
  rw [lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)]
  have he (i : ι) : (∫⁻ t, ‖F i t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, ‖F i t‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
  simp_rw [he]
  exact h.tsum_ofReal_lt_top

private lemma ms_norm_to_mellin (s : ℝ) (B : ℝ → ℂ) :
    ((∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖ : ℝ) : ℂ) =
      mellin (fun t => (‖B t‖ : ℂ)) (s : ℂ) := by
  rw [← integral_complex_ofReal, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht),
    Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]

private lemma ms_scaled_norm_integral (s : ℝ) (B : ℝ → ℂ) (c : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * (c * B (a * t))‖) =
      ‖c‖ * (a ^ (-s) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖) := by
  have he (t : ℝ) :
      ‖(t : ℂ) ^ ((s : ℂ) - 1) * (c * B (a * t))‖ =
        ‖c‖ * ‖(t : ℂ) ^ ((s : ℂ) - 1) * B (a * t)‖ := by
    rw [mul_left_comm, norm_mul]
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  apply Complex.ofReal_injective
  rw [ms_norm_to_mellin s (fun t => B (a * t)), Complex.ofReal_mul,
    ms_norm_to_mellin s B, Complex.ofReal_cpow ha.le, Complex.ofReal_neg]
  exact mellin_comp_mul_left (fun t => (‖B t‖ : ℂ)) (s : ℂ) ha

lemma ms_mellin_sum {ι : Type} (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (B : ℝ → ℂ) (hB : ContDiff ℝ ∞ B)
    (hbc : HasCompactSupport B) (_hbs : tsupport B ⊆ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs : 1 < s) (hsum : Summable (fun i => q i ^ (-s))) :
    HasMellin (fun t : ℝ => ∑' i, c i * B (q i * t)) (s : ℂ)
      (mellin B (s : ℂ) * ∑' i, c i * (((q i) ^ (-s) : ℝ) : ℂ)) := by
  have hq' (i : ι) : 0 < q i := zero_lt_one.trans_le (hq i)
  have : Countable ι := Set.countable_univ_iff.mp <|
    hsum.countable_support.mono fun i _ => (Real.rpow_pos_of_pos (hq' i) (-s)).ne'
  have hb : MellinConvergent B (s : ℂ) := by
    have hp : 0 < ((s : ℂ) - 1).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using sub_pos.mpr hs
    let W : ℝ → ℂ := fun t => (t : ℂ) ^ ((s : ℂ) - 1)
    have hw : Continuous W := Complex.continuous_ofReal_cpow_const hp
    have hi : Integrable (W * B) (volume : Measure ℝ) :=
      (hw.mul hB.continuous).integrable_of_hasCompactSupport (hbc.mul_left (f := W))
    exact hi.integrableOn
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ι → ℝ → ℂ := fun i t => (t : ℂ) ^ ((s : ℂ) - 1) * (c i * B (q i * t))
  have hF : ∀ i, Integrable (F i) μ := fun i =>
    ((MellinConvergent.comp_mul_left (hq' i)).mpr hb).const_smul (c i)
  let L := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hsumF : Summable (fun i => ∫ t, ‖F i t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hsum.mul_right L)
    intro i
    dsimp only [F, μ]
    rw [ms_scaled_norm_integral s B (c i) (hq' i)]
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (hq' i).le _) hL) (hc i)
  unfold HasMellin MellinConvergent IntegrableOn mellin
  simp only [smul_eq_mul, ← tsum_mul_left]
  refine ⟨ms_integrable_series hF hsumF,
    (integral_tsum_of_summable_integral_norm hF hsumF).symm.trans ?_⟩
  refine tsum_congr fun i => ?_
  change mellin (fun t => c i • B (q i * t)) (s : ℂ) =
    mellin B (s : ℂ) * (c i * ((q i ^ (-s) : ℝ) : ℂ))
  rw [mellin_const_smul (fun t => B (q i * t)) _ (c i), mellin_comp_mul_left B _ (hq' i),
    Complex.ofReal_cpow (hq' i).le, Complex.ofReal_neg, smul_eq_mul, smul_eq_mul]
  ring

/-- Rapid decay at zero and vanishing past one suffice for an entire Mellin transform. -/
lemma ms_entire (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0)) (ht : ∀ t : ℝ, 1 ≤ t → f t = 0)
    (hb : ∀ k : ℕ, f =O[𝓝[>] (0 : ℝ)] fun t => t ^ k) :
    Differentiable ℂ (mellin f) := by
  intro z
  obtain ⟨n, hn⟩ := exists_nat_gt (-(z.re - 1))
  refine mellin_differentiableAt_of_isBigO_rpow (a := z.re + 1) (b := z.re - 1)
    (hc.locallyIntegrableOn measurableSet_Ioi) ?_ (by linarith) ((hb n).trans ?_) (by linarith)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t h
    rw [ht t h, norm_zero, one_mul]
    exact norm_nonneg _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (show (0 : ℝ) < 1 from zero_lt_one))] with t ht hut
    have h0 : 0 < t := ht
    have h1 : t < 1 := hut
    simp only [one_mul, Real.norm_eq_abs, abs_of_pos (pow_pos h0 n),
      abs_of_pos (Real.rpow_pos_of_pos h0 (-(z.re - 1)))]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hn.le

lemma ms_mellin_bump (B : ℝ → ℂ) (hB : ContDiff ℝ ∞ B) (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) :
    Differentiable ℂ (mellin B) := by
  apply ms_entire B hB.continuous.continuousOn
  · intro t ht
    exact image_eq_zero_of_notMem_tsupport fun h => (hbs h).2.not_ge ht
  · intro k
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hz : (0 : ℝ) ∉ tsupport B := fun h => (lt_irrefl _ (hbs h).1)
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hz).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht
    change B t = 0 at ht
    rw [ht, norm_zero, one_mul]
    exact norm_nonneg _

def msFactor (a : ℝ) (w z : ℂ) : ℂ := 1 - w * Complex.exp ((Real.log a : ℂ) * (1-z))

lemma ms_factor_entire (a : ℝ) (w : ℂ) : Differentiable ℂ (msFactor a w) := by
  unfold msFactor
  fun_prop

lemma ms_factor_deriv (a : ℝ) :
    deriv (msFactor a 1) 1 = (Real.log a : ℂ) := by
  have h := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
    ((((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_mul (Real.log a : ℂ)).cexp.const_mul 1))
  unfold msFactor
  simpa only [sub_self, mul_zero, Complex.exp_zero, one_mul, mul_one,
    mul_neg, neg_neg, zero_sub, Pi.sub_def] using h.deriv

lemma ms_transform (f : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (w z : ℂ)
    (hf : MellinConvergent f z) :
    mellin (fun t => f t - ((a : ℂ) * w) * f (a * t)) z =
      msFactor a w z * mellin f z := by
  have h := hasMellin_const_smul ((MellinConvergent.comp_mul_left ha).mpr hf) ((a : ℂ) * w)
  have e := (hasMellin_sub hf h.1).2
  rw [h.2, mellin_comp_mul_left _ _ ha] at e
  have he : (a : ℂ) * (a : ℂ) ^ (-z) =
      Complex.exp ((Real.log a : ℂ) * (1-z)) := by
    rw [Complex.ofReal_log ha.le, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]
  simp only [smul_eq_mul] at e
  rw [e, msFactor, ← he]
  ring

lemma ms_continuous {ι : Type} (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite) (c : ι → ℂ) (B : ℝ → ℂ)
    (hB : Continuous B) (hbs : tsupport B ⊆ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ => ∑' i, c i * B (q i * t)) (Ioi 0) ∧
      ∀ t : ℝ, 1 ≤ t → (∑' i, c i * B (q i * t)) = 0 := by
  have hz (i : ι) (t : ℝ) (h : 1 ≤ q i * t) : c i * B (q i * t) = 0 := by
    have hn : q i * t ∉ tsupport B := fun he => (not_lt_of_ge h) (hbs he).2
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  constructor
  · intro x hx
    change 0 < x at hx
    let S := (hf (1 / (x / 2))).toFinset
    have hcont : Continuous (fun t : ℝ => ∑ i ∈ S, c i * B (q i * t)) := by
      refine continuous_finsetSum S fun i _ => ?_
      exact continuous_const.mul (hB.comp (continuous_const.mul continuous_id))
    refine (hcont.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with t ht
    refine tsum_eq_sum (s := S) fun i hi => hz i t ?_
    have hqi : 1 / (x / 2) < q i := by
      exact lt_of_not_ge fun hle => hi ((hf (1 / (x / 2))).mem_toFinset.mpr hle)
    exact ((div_lt_iff₀ (half_pos hx)).mp hqi).le.trans
      (mul_le_mul_of_nonneg_left (le_of_lt ht) (zero_le_one.trans (hq i)))
  · intro t ht
    have hzero (i : ι) := hz i t (one_le_mul_of_one_le_of_one_le (hq i) ht)
    simp only [hzero, tsum_zero]

lemma ms_absfinite (K : Type) [Field K] [NumberField K] (r : ℝ) :
    {i : (Ideal (𝓞 K))⁰ | (Ideal.absNorm i.1 : ℝ) ≤ r}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊r⌋₊).subset ?_
  intro i hi
  exact Nat.le_floor (show (Ideal.absNorm i.1 : ℝ) ≤ r from hi)

lemma ms_choose_exp (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (z : ℂ) (hz : z ≠ 1) :
    ∃ k : ℕ, 0 < k ∧
      Complex.exp ((Real.log (((1+k*m)^d : ℕ) : ℝ) : ℂ) * (1-z)) ≠ 1 := by
  by_contra! hall
  let a (k : ℕ) := 1 + (k : ℝ) * m
  let w : ℂ := (d : ℂ) * (1 - z)
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (sub_ne_zero.mpr hz.symm)
  have he (k : ℕ) (hk : 0 < k) : Complex.exp ((Real.log (a k) : ℂ) * w) = 1 := by
    have h := hall k hk
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm (d : ℂ), mul_assoc] at h
    exact h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hm')
  let q (k : ℕ) := Real.log (a k + m) - Real.log (a k)
  have hq : Tendsto q atTop (𝓝 0) := (Real.tendsto_log_comp_add_sub_log m).comp ha
  have hi : Tendsto (fun k => q k * w.im) atTop (𝓝 0) := by
    simpa only [zero_mul] using hq.mul_const w.im
  obtain ⟨k, hk, hlo, hhi⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hi.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))).exists
  have hsucc : a (k + 1) = a k + m := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hone : Complex.exp ((q k : ℂ) * w) = 1 := by
    unfold q
    rw [← hsucc, Complex.ofReal_sub, sub_mul, Complex.exp_sub, he (k + 1) (Nat.succ_pos _),
      he k hk, div_one]
  have hpos : 0 < q k := sub_pos.mpr
    (Real.log_lt_log (by unfold a; positivity) (lt_add_of_pos_right _ hm'))
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hw
  rw [← Complex.log_exp (x := (q k : ℂ) * w) (by rw [Complex.im_ofReal_mul]; exact hlo)
    (by rw [Complex.im_ofReal_mul]; exact hhi.le), hone, Complex.log_one]

lemma ms_choose (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ) (hz : ∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (α : K)) → χ (Ideal.span {α}) = 1) (z : ℂ) :
    ∃ I : (Ideal (𝓞 K))⁰, 1 < (Ideal.absNorm I.1 : ℝ) ∧ IsCoprime I.1 f ∧ χ I.1 = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (Ideal.absNorm I.1 : ℝ) : ℂ) * (1-z)) ≠ 1) := by
  have hm : 0 < Ideal.absNorm f :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf)
  let d := Module.finrank ℤ (𝓞 K)
  have hd : 0 < d := by
    unfold d
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos
  obtain ⟨k, hk, he⟩ : ∃ k : ℕ, 0 < k ∧
      (z ≠ 1 → Complex.exp ((Real.log (((1 + k * Ideal.absNorm f) ^ d : ℕ) : ℝ) : ℂ) *
        (1-z)) ≠ 1) := by
    by_cases h : z = 1
    · exact ⟨1, Nat.one_pos, fun hn => (hn h).elim⟩
    obtain ⟨k, hk, he⟩ := ms_choose_exp (Ideal.absNorm f) d hm hd z h
    exact ⟨k, hk, fun _ => he⟩
  let n := 1 + k * Ideal.absNorm f
  have hn : 1 < n := lt_add_of_pos_right 1 (Nat.mul_pos hk hm)
  have hn₀ : 0 < n := Nat.one_pos.trans hn
  let J : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hJ : Ideal.absNorm J = n ^ d := Ideal.absNorm_span_natCast (S := 𝓞 K) n
  have hJ₁ : 1 < Ideal.absNorm J := by
    rw [hJ]
    exact one_lt_pow₀ hn hd.ne'
  have hJ₀ : J ∈ (Ideal (𝓞 K))⁰ :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (Nat.one_pos.trans hJ₁)
  have hχ : χ J = 1 := by
    refine hr (n : 𝓞 K) (Nat.cast_ne_zero.mpr hn₀.ne') ?_ ?_
    · unfold n
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_sub_cancel_left]
      exact f.mul_mem_left _ f.absNorm_mem
    · intro τ
      rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast]
      exact Nat.cast_pos.mpr hn₀
  refine ⟨⟨J, hJ₀⟩, ?_, ?_, hχ, ?_⟩
  · change 1 < (Ideal.absNorm J : ℝ)
    exact_mod_cast hJ₁
  · by_contra hc
    exact one_ne_zero (hχ.symm.trans (hz J hc))
  · change z ≠ 1 → Complex.exp ((Real.log (Ideal.absNorm J : ℝ) : ℂ) * (1-z)) ≠ 1
    rw [hJ]
    exact he

section MellinSeries
variable {ι : Type} (q : ι → ℝ) (c : ι → ℂ)

def msSum (B : ℝ → ℂ) (t : ℝ) : ℂ := ∑' i, c i * B (q i * t)

def msDelta (j : ι) (B : ℝ → ℂ) (t : ℝ) : ℂ :=
  msSum q c B t - ((q j : ℂ) * c j) * msSum q c B (q j * t)

def msL (s : ℝ) : ℂ := ∑' i, c i * (((q i) ^ (-s) : ℝ) : ℂ)

def msRapid : Prop :=
  ∀ j : ι, c j ≠ 0 → ∀ B : ℝ → ℂ, ContDiff ℝ ∞ B → HasCompactSupport B →
    tsupport B ⊆ Ioo (0 : ℝ) 1 → ∀ k : ℕ, msDelta q c j B =O[𝓝[>] (0 : ℝ)] fun t => t ^ k

variable (hq : ∀ i, 1 ≤ q i) (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hsum : ∀ s : ℝ, 1 < s → Summable (fun i => q i ^ (-s)))
    (hr : msRapid q c)

include hq hf hc hsum hr in
lemma ms_pair (j : ι) (hj : c j ≠ 0) (z : ℂ) :
    ∃ F B : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ B ∧ B z ≠ 0 ∧
      ∀ s : ℝ, 1 < s → F s = B s * msFactor (q j) (c j) s * msL q c s := by
  obtain ⟨B, hb, hbc, hbs, hn⟩ := ms_bump z
  have ha := zero_lt_one.trans_le (hq j)
  refine ⟨mellin (msDelta q c j B), mellin B, ?_, ms_mellin_bump B hb hbs, hn, ?_⟩
  · obtain ⟨hcont, htop⟩ := ms_continuous q hq hf c B hb.continuous hbs
    change ContinuousOn (msSum q c B) (Ioi 0) at hcont
    change ∀ t : ℝ, 1 ≤ t → msSum q c B t = 0 at htop
    refine ms_entire _ ?_ ?_ (hr j hj B hb hbc hbs)
    · exact hcont.sub (continuousOn_const.mul
        (hcont.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => mul_pos ha ht)))
    · intro t ht
      rw [msDelta, htop t ht, htop _ (one_le_mul_of_one_le_of_one_le (hq j) ht), mul_zero, sub_zero]
  · intro s hs
    have hm := ms_mellin_sum q hq c hc B hb hbc hbs s hs (hsum s hs)
    change HasMellin (msSum q c B) (s : ℂ) (mellin B s * msL q c s) at hm
    unfold msDelta
    rw [ms_transform _ _ ha _ _ hm.1, hm.2]
    ring
end MellinSeries

/-- The normalising factor has a removable zero at one. At any other
point choose a new dilation to avoid its discrete set of zeros. -/
lemma ms_regular {ι : Type} (q : ι → ℝ) (c : ι → ℂ)
    (hq : ∀ i, 1 ≤ q i) (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hsum : ∀ s : ℝ, 1 < s → Summable (fun i => q i ^ (-s)))
    (hr : msRapid q c)
    (hch : ∀ z : ℂ, ∃ j, 1 < q j ∧ c j = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (q j) : ℂ) * (1-z)) ≠ 1)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ((∃ j, c j ≠ 0 ∧ c j ≠ 1) → F 1 = 0) ∧
      ∀ s : ℝ, 1 < s → F s = ((s : ℂ) - 1) * msL q c s := by
  let S (s : ℝ) := ((s : ℂ) - 1) * msL q c s
  have hloc (z : ℂ) : ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      G z ≠ 0 ∧ ∀ s : ℝ, 1 < s → F s = G s * S s := by
    obtain ⟨j, hj, he, hz⟩ := hch z
    obtain ⟨F, B, hF, hB, hn, h⟩ := ms_pair q c hq hf hc hsum hr j (he ▸ one_ne_zero) z
    rw [he] at h
    let g := msFactor (q j) 1
    have hg : Differentiable ℂ g := ms_factor_entire _ _
    have hd : Differentiable ℂ (dslope g 1) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)
    refine ⟨F, fun w => B w * dslope g 1 w, hF, hB.mul hd, mul_ne_zero hn ?_, ?_⟩
    · by_cases hz1 : z = 1
      · rw [hz1, dslope_same, ms_factor_deriv]
        exact Complex.ofReal_ne_zero.mpr (Real.log_pos hj).ne'
      · intro heq
        have ht := sub_smul_dslope g 1 z
        rw [heq, smul_zero] at ht
        apply hz hz1
        exact Eq.symm (sub_eq_zero.mp (by simpa [g, msFactor] using ht.symm))
    · intro s hs
      have ht := sub_smul_dslope g 1 (s : ℂ)
      rw [smul_eq_mul, show g 1 = 0 by simp [g, msFactor], sub_zero] at ht
      rw [h s hs]
      change B s * g s * msL q c s = B s * dslope g 1 s * (((s : ℂ) - 1) * msL q c s)
      rw [← ht]
      ring
  obtain ⟨T, hT, ht⟩ := ms_glue S hloc
  refine ⟨T, hT, ?_, ht⟩
  rintro ⟨j, hj, hj'⟩
  obtain ⟨F, B, hF, hB, hn, h⟩ := ms_pair q c hq hf hc hsum hr j hj 1
  have he := ms_identity (fun w => B w * msFactor (q j) (c j) w * T w) (fun w => (w - 1) * F w)
    ((hB.mul (ms_factor_entire _ _)).mul hT) ((differentiable_id.sub_const 1).mul hF) (by
      intro s hs
      rw [h s hs, ht s hs]
      unfold S
      ring)
  have h1 := congrFun he 1
  simp only [msFactor, sub_self, mul_zero, Complex.exp_zero, mul_one, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm hj')))

/-! ## Finite differences of weighted lattice sums -/

private def smDiff {V : Type} [NormedAddCommGroup V] {E : Type} [NormedAddCommGroup E]
    (v : V) (f : V → E) : V → E := fun x => f (x + v) - f x

private lemma sm_diff_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E)
    (hf : Differentiable ℝ f) (v : V) (n : ℕ) (x : V) :
    HasFDerivAt ((smDiff v)^[n] f) (((smDiff v)^[n] (fderiv ℝ f)) x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasFDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ht := (hasFDerivAt_comp_add_right (x := x) v).mpr (ih (x + v))
    exact ht.sub (ih x)

/-- Each further difference contributes a factor of the step length, by
the mean value inequality applied to the preceding difference. -/
lemma sm_diff_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v x : V, ‖((smDiff v)^[n] f) x‖ ≤ C * ‖v‖ ^ n := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun _ x => ?_⟩
    rw [pow_zero, mul_one]
    exact hC x
  | succ n ih =>
    obtain ⟨hd, hs⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨C, hC, hb⟩ := ih (E := V →L[ℝ] E) (fderiv ℝ f) hs (hc.fderiv ℝ)
    refine ⟨C, hC, fun v x => ?_⟩
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (s := Set.univ) (f := (smDiff v)^[n] f)
      (f' := (smDiff v)^[n] (fderiv ℝ f)) (C := C * ‖v‖ ^ n)
      (fun z _ => (sm_diff_deriv f hd v n z).hasFDerivWithinAt)
      (fun z _ => hb v z) convex_univ (Set.mem_univ x) (Set.mem_univ (x + v))
    rw [add_sub_cancel_left, mul_assoc, ← pow_succ] at h
    rw [Function.iterate_succ_apply']
    exact h

lemma ms_diff_support {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hc : HasCompactSupport f) (b : V) (r n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ x : V,
      ((smDiff (u • b))^[n] f) (u • (x + r • b)) ≠ 0 → u * (1 + ‖x‖) ≤ R := by
  induction n generalizing r with
  | zero =>
    have hcompact : IsCompact (tsupport f) := hc
    obtain ⟨M, hM, hb⟩ := hcompact.isBounded.exists_pos_norm_le
    refine ⟨1 + (M + ‖r • b‖), by positivity, ?_⟩
    intro u hu hu1 x hn
    change f (u • (x + r • b)) ≠ 0 at hn
    have hmem : u • (x + r • b) ∈ tsupport f := subset_tsupport f hn
    have hshift : ‖u • (r • b)‖ ≤ ‖r • b‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hu1
    have htri := norm_sub_le (u • (x + r • b)) (u • (r • b))
    rw [← smul_sub, add_sub_cancel_right] at htri
    have hx := htri.trans (add_le_add (hb _ hmem) hshift)
    rw [norm_smul, Real.norm_of_nonneg hu.le] at hx
    rw [mul_add, mul_one]
    exact add_le_add hu1 hx
  | succ n ih =>
    obtain ⟨R, hR, h0⟩ := ih r
    obtain ⟨S, _, h1⟩ := ih (r + 1)
    refine ⟨max R S, hR.trans_le (le_max_left R S), ?_⟩
    intro u hu hu1 x hn
    rw [Function.iterate_succ_apply'] at hn
    let g := (smDiff (u • b))^[n] f
    change g (u • (x + r • b) + u • b) - g (u • (x + r • b)) ≠ 0 at hn
    by_cases h : g (u • (x + r • b)) = 0
    · rw [h, sub_zero] at hn
      have h' : g (u • (x + (r + 1) • b)) ≠ 0 := by
        rw [add_smul, one_smul, ← add_assoc, smul_add]
        exact hn
      exact (h1 u hu hu1 x h').trans (le_max_right _ _)
    · exact (h0 u hu hu1 x h).trans (le_max_left _ _)

def msStep (T : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ := fun r t => T (r + 1) t - T r t

private lemma ms_period_step (T : ℕ → ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hp : ∀ r, T (r + N) = T r) (k : ℕ)
    (h : ∀ r, msStep (msStep T) r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k)) (r : ℕ) :
    msStep T r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have ha (m : ℕ) :
      (fun t => msStep T (r + m) t - msStep T r t) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) ∧
      (fun t => (m : ℂ) * msStep T r t - (T (r + m) t - T r t))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
    induction m with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_self]
      exact ⟨isBigO_zero _ _, isBigO_zero _ _⟩
    | succ m ih =>
      constructor
      · refine ((h (r + m)).add ih.1).congr_left ?_
        intro t
        change msStep T (r + m + 1) t - msStep T (r + m) t +
            (msStep T (r + m) t - msStep T r t) = msStep T (r + m + 1) t - msStep T r t
        ring
      · refine (ih.2.sub ih.1).congr_left ?_
        intro t
        change (m : ℂ) * msStep T r t - (T (r + m) t - T r t) -
            (T (r + m + 1) t - T (r + m) t - msStep T r t) =
          (m.succ : ℂ) * msStep T r t - (T (r + m + 1) t - T r t)
        rw [Nat.cast_succ]
        ring
  have hfull := (ha N).2
  simp only [hp r, sub_self, sub_zero] at hfull
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact (isBigO_const_mul_left_iff (f := msStep T r) hn).mp hfull

lemma ms_period (T : ℕ → ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hp : ∀ r, T (r + N) = T r) (k n : ℕ)
    (h : ∀ r, (msStep^[n + 1] T) r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    (fun t => T 1 t - T 0 t) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  suffices hs : ∀ r, msStep T r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) from hs 0
  induction n generalizing T with
  | zero => exact h
  | succ n ih =>
    have hp' : ∀ r, msStep T (r + N) = msStep T r := by
      intro r
      funext t
      change T (r + N + 1) t - T (r + N) t = T (r + 1) t - T r t
      rw [show r + N + 1 = r + 1 + N by omega, hp (r + 1), hp r]
    exact ms_period_step T N hN hp k (ih (msStep T) hp' h)

lemma ms_scale (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) (T : ℝ → ℂ)
    (h : ∀ k : ℕ, T =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ k)) (k : ℕ) :
    (fun t : ℝ => T ((t / a) ^ ((d : ℝ)⁻¹))) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have hd' : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd)
  have hdiv : Tendsto (fun t : ℝ => t / a) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_div] using ht.div_const a
  have hu : Tendsto (fun t : ℝ => (t / a) ^ ((d : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdiv.rpow_const_nhds_zero hd', ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos (div_pos (show 0 < t from ht) ha) _
  refine ((h (d * k)).comp_tendsto hu).trans ?_
  refine (isBigO_const_mul_self (a ^ k)⁻¹ (fun t : ℝ => t ^ k) _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change (a ^ k)⁻¹ * t ^ k = ((t / a) ^ ((d : ℝ)⁻¹)) ^ (d * k)
  rw [pow_mul, Real.rpow_inv_natCast_pow (div_pos (show 0 < t from ht) ha).le hd.ne',
    div_pow, div_eq_mul_inv, mul_comm]

section Lattice
variable {A V : Type} [AddCommGroup A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : A →+ V) (w : A → ℂ) (a : A) (f : V → ℂ)

def msTranslate (r : ℕ) (u : ℝ) : ℂ :=
  ∑' x, w x * f (u • (e x + r • e a))

lemma ms_translate_period (N : ℕ) (hw : ∀ x, w (x + N • a) = w x) (r : ℕ) :
    msTranslate e w a f (r+N) = msTranslate e w a f r := by
  funext u
  unfold msTranslate
  conv_rhs => rw [← (Equiv.addRight (N • a)).tsum_eq]
  apply tsum_congr
  intro x
  simp only [Equiv.coe_addRight, hw x, map_add, map_nsmul, add_smul]
  rw [add_comm (r • e a), add_assoc]

lemma ms_lattice_sum (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite) (hc : HasCompactSupport f)
    (b : V) (u : ℝ) (hu : 0 < u) :
    Summable (fun x => w x * f (u • (e x + b))) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : V) |>.mp hc.isCompact.isBounded
  refine summable_of_ne_finset_zero (s := (he (R/u + ‖b‖)).toFinset) ?_
  intro x hx
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ?_)
  intro ht
  apply hx
  apply (he (R/u + ‖b‖)).mem_toFinset.mpr
  change ‖e x‖ ≤ R/u + ‖b‖
  have hb := Metric.mem_closedBall.mp (hR ht)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hu.le] at hb
  have hh := (le_div_iff₀' hu).mpr hb
  calc
    _ = ‖e x + b - b‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖e x + b‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr

lemma ms_iterate_eq (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite) (hc : HasCompactSupport f)
    (u : ℝ) (hu : 0 < u) (n r : ℕ) :
    HasSum (fun x => w x * ((smDiff (u • e a))^[n] f) (u • (e x + r • e a)))
      ((msStep^[n] (msTranslate e w a f)) r u) := by
  induction n generalizing r with
  | zero => exact (ms_lattice_sum e w f he hc (r • e a) u hu).hasSum
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ((ih (r+1)).sub (ih r)).congr_fun ?_
    intro x
    simp only [smDiff, mul_sub, add_smul, one_smul, ← add_assoc, smul_add]

private lemma ms_scalar_bound (u b y C R : ℝ) (k d : ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hb : 0 ≤ b) (hy : 0 < y) (hc : 0 ≤ C) (hr : u * y ≤ R) :
    C * (u*b) ^ (k+d+1) ≤ (C * b ^ (k+d+1) * R^d) * u^k * y⁻¹^d := by
  have h := (le_div_iff₀ hy).mpr hr
  rw [div_eq_mul_inv] at h
  calc
    _ = C * b^(k+d+1) * u^k * u^d * u := by rw [mul_pow, pow_succ u, pow_add u]; ring
    _ ≤ C * b^(k+d+1) * u^k * u^d := mul_le_of_le_one_right (by positivity) hu'
    _ ≤ C * b^(k+d+1) * u^k * (R*y⁻¹)^d := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A translation of finite order on a weighted lattice has rapidly
decaying discrepancy. Bound high differences term by term and then use
periodicity to descend to a first difference. -/
lemma ms_lattice (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite)
    (hd : ∃ d : ℕ, Summable (fun x => (1 + ‖e x‖)⁻¹ ^ d))
    (hw : ∀ x, ‖w x‖ ≤ 1) (N : ℕ) (hN : 0 < N) (hp : ∀ x, w (x + N • a) = w x)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    (fun u => msTranslate e w a f 1 u - msTranslate e w a f 0 u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨d, hd⟩ := hd
  refine ms_period _ N hN (ms_translate_period e w a f N hp) k (k+d) ?_
  intro r
  let n := k+d+1
  obtain ⟨R, hR, hcut⟩ := ms_diff_support f hc (e a) r n
  obtain ⟨C, hC, hbd⟩ := sm_diff_bound f hf hc n
  let M := C * ‖e a‖ ^ n * R ^ d
  let W := fun x => (1 + ‖e x‖)⁻¹ ^ d
  refine Asymptotics.IsBigO.of_bound (M * ∑' x, W x) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with u hu hu'
  have h0 : 0 < u := hu
  have h1 : u < 1 := hu'
  let D := fun x => ((smDiff (u • e a))^[n] f) (u • (e x + r • e a))
  have hb (x : A) : ‖w x * D x‖ ≤ M * u^k * W x := by
    by_cases hx : D x = 0
    · rw [hx, mul_zero, norm_zero]
      unfold M W
      positivity
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans ?_
    have h := hbd (u • e a) (u • (e x + r • e a))
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h
    exact h.trans (ms_scalar_bound u ‖e a‖ (1 + ‖e x‖) C R k d h0 h1.le
      (norm_nonneg _) (by positivity) hC (hcut u h0 h1.le (e x) hx))
  have ht := ms_iterate_eq e w a f he hc u h0 n r
  have hs := ht.summable.norm
  rw [← ht.tsum_eq, Real.norm_of_nonneg (pow_nonneg h0.le k)]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (hd.mul_left (M * u^k))).trans ?_)
  rw [tsum_mul_left]
  change M * u^k * (∑' x, W x) ≤ _
  exact le_of_eq (by ring)

end Lattice

/-! ## Integral lattices and cosets -/

private lemma ms_inv_shift {E : Type} [NormedAddCommGroup E]
    (n : ℕ) (h : Summable (fun x : E => ‖x‖⁻¹ ^ n)) :
    Summable (fun x : E => (1 + ‖x‖)⁻¹ ^ n) := by
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [eventually_cofinite_ne (0 : E)] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ (1 + ‖x‖)⁻¹ ^ n by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (norm_pos_iff.mpr hx) (le_add_of_nonneg_left zero_le_one)) n

private lemma ms_discrete_sum {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (g : A → E) (hg : ∀ a, g a ∈ L) (hi : Function.Injective g) :
    ∃ d : ℕ, Summable (fun a : A => (1 + ‖g a‖)⁻¹ ^ d) := by
  let f (a : A) : L := ⟨g a, hg a⟩
  have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := exists_nat_gt (Module.finrank ℤ L)
  have hs := ms_inv_shift n (ZLattice.summable_norm_pow_inv L n hn)
  refine ⟨n, ?_⟩
  exact (hs.comp_injective hf).congr fun a => rfl

lemma ms_int_sum (K : Type) [Field K] [NumberField K] :
    ∃ d : ℕ, Summable (fun a : 𝓞 K => (1 + ‖mixedEmbedding K (a : K)‖)⁻¹ ^ d) := by
  refine ms_discrete_sum (mixedEmbedding.integerLattice K)
    (fun a : 𝓞 K => mixedEmbedding K (a : K)) (fun a => ⟨a, rfl⟩) ?_
  exact (mixedEmbedding_injective K).comp RingOfIntegers.coe_injective

lemma ms_int_finite (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {a : 𝓞 K | ‖mixedEmbedding K (a : K)‖ ≤ R}.Finite := by
  obtain ⟨d, hd⟩ := ms_int_sum K
  have ht : 0 < (1 + |R|)⁻¹ ^ d := by positivity
  refine (eventually_cofinite.mp (hd.tendsto_cofinite_zero.eventually_lt_const ht)).subset ?_
  intro a ha
  change ‖mixedEmbedding K (a : K)‖ ≤ R at ha
  change ¬ (1 + ‖mixedEmbedding K (a : K)‖)⁻¹ ^ d < (1 + |R|)⁻¹ ^ d
  exact not_lt.mpr (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) (add_le_add le_rfl (ha.trans (le_abs_self R)))) d)

lemma ms_reps (K : Type) [Field K] [NumberField K] (A J f : Ideal (𝓞 K))
    (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f) :
    ∃ S : Finset (𝓞 K), S.card = Ideal.absNorm A ∧ (∀ a ∈ S, a ∈ J ∧ a ∈ f) ∧
      ∀ x ∈ J, ∃! a, a ∈ S ∧ x - a ∈ A * J := by
  let q := (Ideal.Quotient.mk (A * J)).toAddMonoidHom
  let C := J.toAddSubgroup.map q
  have hq (x y : 𝓞 K) : q x = q y ↔ x - y ∈ A * J :=
    Ideal.Quotient.eq (I := A * J) (x := x) (y := y)
  have hker : q.ker = (A * J).toAddSubgroup := by
    ext x
    change Ideal.Quotient.mk (A * J) x = 0 ↔ x ∈ A * J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hle : (A * J).toAddSubgroup ≤ J.toAddSubgroup := by
    intro x hx
    exact Ideal.mul_le_right (I := A) (J := J) hx
  have hn (I : Ideal (𝓞 K)) (hi : I ≠ 0) : Ideal.absNorm I ≠ 0 := by
    rw [Ideal.zero_eq_bot] at hi
    exact Ideal.absNorm_eq_zero_iff.not.mpr hi
  have hc : Nat.card C = Ideal.absNorm A := by
    apply mul_right_cancel₀ (hn J hJ)
    change Nat.card (J.toAddSubgroup.map q) * J.toAddSubgroup.index =
      Ideal.absNorm A * Ideal.absNorm J
    rw [← AddSubgroup.relIndex_ker, hker, AddSubgroup.relIndex_mul_index hle,
      ← Ideal.absNorm_eq_index, map_mul]
  let : Finite C := Nat.finite_of_card_ne_zero (by rw [hc]; exact hn A hA)
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨a, haA, b, hbf, hab⟩ := ha.exists
  have hs : ∀ c : C, ∃ y : 𝓞 K, y ∈ J ∧ y ∈ f ∧ q y = c.val := by
    intro c
    obtain ⟨x, hx, hxq⟩ := AddSubgroup.mem_map.mp c.property
    change x ∈ J at hx
    refine ⟨b * x, J.mul_mem_left b hx, Ideal.mul_mem_right x f hbf, ?_⟩
    have he : q x = q (b * x) := by
      rw [hq, show x - b * x = a * x by
        rw [← one_sub_mul, ← hab, add_sub_cancel_right]]
      exact Ideal.mul_mem_mul haA hx
    exact he.symm.trans hxq
  choose r hr using hs
  have hinj : Function.Injective r := by
    intro c d h
    apply Subtype.ext
    exact (hr c).2.2.symm.trans ((congrArg q h).trans (hr d).2.2)
  refine ⟨Finset.univ.image r, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hc
  · intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hr c).1, (hr c).2.1⟩
  · intro x hx
    let c : C := ⟨q x, AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩
    refine ⟨r c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c),
      (hq x (r c)).mp (hr c).2.2.symm⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    apply congrArg r
    exact Subtype.ext ((hr d).2.2.symm.trans ((hq x (r d)).mpr hxy).symm)

section IdealLattice
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

def msEmb (K : Type) [Field K] : 𝓞 K →+ mixedSpace K :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom

def msTile (J : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ) (u : ℝ) : ℂ :=
  ∑' x : 𝓞 K, (if x ∈ J then W x else 0) * Φ (u • mixedEmbedding K (x : K))

lemma ms_tile_summable (w : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hc : HasCompactSupport Φ) (u : ℝ) (hu : 0 < u) :
    Summable (fun x : 𝓞 K => w x * Φ (u • mixedEmbedding K (x : K))) := by
  have h := ms_lattice_sum (msEmb K) w Φ (ms_int_finite K) hc 0 u hu
  simp only [add_zero] at h
  exact h

omit [NumberField K] in
lemma ms_multiples (A J : Ideal (𝓞 K)) (a x : 𝓞 K) (ha : a ∈ A*J) :
    x + a ∈ A*J ↔ x ∈ A*J := by
  refine ⟨fun h => ?_, fun h => (A*J).add_mem h ha⟩
  simpa using (A*J).sub_mem h ha

lemma ms_shift_tile (A J f : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hp : ∀ x a, a ∈ f → W (x+a) = W x) (a : 𝓞 K) (ha : a ∈ f) (u : ℝ) :
    msTranslate (msEmb K) (fun x => if x ∈ A*J then W x else 0) a Φ 1 u =
      ∑' x : 𝓞 K, (if x-a ∈ A*J then W x else 0) * Φ (u • mixedEmbedding K (x : K)) := by
  unfold msTranslate
  conv_rhs => rw [← (Equiv.addRight a).tsum_eq]
  apply tsum_congr
  intro x
  simp only [Equiv.coe_addRight, add_sub_cancel_right, hp x a ha, one_smul]
  rw [← map_add]
  rfl

lemma ms_tile_sum (A J f : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hc : HasCompactSupport Φ) (hp : ∀ x a, a ∈ f → W (x+a) = W x)
    (S : Finset (𝓞 K)) (ha : ∀ a ∈ S, a ∈ J ∧ a ∈ f)
    (hr : ∀ x ∈ J, ∃! a, a ∈ S ∧ x - a ∈ A * J)
    (u : ℝ) (hu : 0 < u) :
    (∑ a ∈ S, msTranslate (msEmb K) (fun x => if x ∈ A*J then W x else 0) a Φ 1 u) =
      msTile J W Φ u := by
  let H (a x : 𝓞 K) := (if x-a ∈ A*J then W x else 0) * Φ (u • mixedEmbedding K (x : K))
  have ht (a : 𝓞 K) (_ : a ∈ S) : Summable (H a) :=
    ms_tile_summable _ Φ hc u hu
  refine (Finset.sum_congr rfl (fun a h => ms_shift_tile A J f W Φ hp a (ha a h).2 u)).trans ?_
  rw [← Summable.tsum_finsetSum ht]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ J
  · obtain ⟨a, ⟨ha', hxa⟩, huniq⟩ := hr x hx
    rw [Finset.sum_eq_single_of_mem a ha']
    · simp [H, hx, hxa]
    · intro b hb hba
      have hn : x - b ∉ A*J := fun h => hba (huniq b ⟨hb,h⟩)
      simp [H, hn]
  · rw [if_neg hx, zero_mul]
    refine Finset.sum_eq_zero fun a ha' => ?_
    have hn : x-a ∉ A*J := by
      intro h
      apply hx
      have h' : x-a ∈ J := Ideal.mul_le_right (I := A) (J := J) h
      simpa using J.add_mem h' (ha a ha').1
    simp [H, hn]

lemma ms_tile_rapid (A J f : Ideal (𝓞 K)) (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f)
    (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hb : ∀ x, ‖W x‖ ≤ 1) (hp : ∀ x a, a ∈ f → W (x+a) = W x)
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (k : ℕ) :
    (fun u => msTile J W Φ u - (Ideal.absNorm A : ℂ) * msTile (A*J) W Φ u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨S, hS, hrep, huniq⟩ := ms_reps K A J f hA hJ ha
  let w := fun x => if x ∈ A*J then W x else 0
  have hw (x : 𝓞 K) : ‖w x‖ ≤ 1 := by
    unfold w
    split
    · exact hb x
    · simp
  let N := Ideal.absNorm A
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hA)
  let T (a : 𝓞 K) := msTranslate (msEmb K) w a Φ
  have h (a : 𝓞 K) (hmem : a ∈ S) :
      (fun u => T a 1 u - T a 0 u) =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
    refine ms_lattice (msEmb K) w a Φ (ms_int_finite K) (ms_int_sum K) hw N hN ?_ hΦ hc k
    intro x
    have ham : N • a ∈ A*J := by
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem A) (hrep a hmem).1
    have hf : N • a ∈ f := f.nsmul_mem (hrep a hmem).2 N
    unfold w
    rw [ms_multiples A J _ x ham, hp x _ hf]
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h0 (a : 𝓞 K) : T a 0 u = msTile (A*J) W Φ u := by
    simp only [T, msTranslate, zero_smul, add_zero]
    rfl
  rw [Finset.sum_sub_distrib, ms_tile_sum A J f W Φ hc hp S hrep huniq u hu]
  simp only [h0, Finset.sum_const, nsmul_eq_mul, hS]
end IdealLattice

/-! ## Signs and periodic weights -/

open NumberField.InfinitePlace in
lemma ms_real_ne (K : Type) [Field K] [NumberField K] (x : mixedEmbedding.mixedSpace K)
    (hx : mixedEmbedding.norm x ≠ 0) (w : {w : InfinitePlace K // IsReal w}) :
    x.1 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.mp hx w.1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2] at h
  exact norm_ne_zero_iff.mp h

open NumberField.InfinitePlace in
lemma ms_norm_smooth (K : Type) [Field K] [NumberField K] (x : mixedEmbedding.mixedSpace K)
    (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ (mixedEmbedding.norm (K := K)) x := by
  change ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K =>
    ∏ w : InfinitePlace K, mixedEmbedding.normAtPlace w y ^ mult w) x
  refine contDiffAt_prod (f := fun (w : InfinitePlace K) (y : mixedEmbedding.mixedSpace K) =>
    mixedEmbedding.normAtPlace w y ^ mult w) ?_
  intro w _
  rcases isReal_or_isComplex w with hw | hw
  · let v : {u : InfinitePlace K // IsReal u} := ⟨w, hw⟩
    have he : ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K => y.1 v) x :=
      (contDiffAt_apply ℝ ℝ v x.1).comp x contDiffAt_fst
    simp only [mixedEmbedding.normAtPlace_apply_of_isReal hw, hw.mult_eq_one, pow_one]
    exact he.norm ℝ (ms_real_ne K x hx v)
  · let v : {u : InfinitePlace K // IsComplex u} := ⟨w, hw⟩
    have he : ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K => y.2 v) x :=
      (contDiffAt_apply ℝ ℂ v x.2).comp x contDiffAt_snd
    simp only [mixedEmbedding.normAtPlace_apply_of_isComplex hw, hw.mult_eq_two]
    exact he.norm_sq ℝ

section Signs
open NumberField.InfinitePlace NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

abbrev msSigns (K : Type) [Field K] := Set {w : InfinitePlace K // IsReal w}

lemma ms_sign_loc (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ∀ᶠ y in 𝓝 x, signSet y = signSet x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ w : {w : InfinitePlace K // IsReal w},
      y.1 w ≤ 0 ↔ x.1 w ≤ 0 := by
    refine Filter.eventually_all.mpr fun w => ?_
    have hw := ms_real_ne K x hx w
    have hcont : Continuous (fun y : mixedSpace K => y.1 w) :=
      (continuous_apply w).comp continuous_fst
    rcases lt_or_gt_of_ne hw with hn | hp
    · filter_upwards [(hcont.tendsto x).eventually (gt_mem_nhds hn)] with y hy
      exact iff_of_true (le_of_lt hy) hn.le
    · filter_upwards [(hcont.tendsto x).eventually (lt_mem_nhds hp)] with y hy
      exact iff_of_false (not_le_of_gt hy) hp.not_ge
  exact h.mono fun y hy => Set.ext hy

omit [NumberField K] in
lemma ms_sign_smul (x : mixedSpace K) (u : ℝ) (hu : 0 < u) :
    signSet (u • x) = signSet x := by
  ext w
  change u * x.1 w ≤ 0 ↔ x.1 w ≤ 0
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ hu (b := x.1 w) (c := 0))

def msPiece (Φ : mixedSpace K → ℂ) (s : msSigns K) (x : mixedSpace K) : ℂ :=
  if s = signSet x then Φ x else 0

lemma ms_piece_smooth (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (s : msSigns K) :
    ContDiff ℝ ∞ (msPiece Φ s) ∧ HasCompactSupport (msPiece Φ s) := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : mixedEmbedding.norm x = 0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hz x hx] with y hy
      simp [msPiece, hy]
    · by_cases hs : s = signSet x
      · refine hΦ.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [ms_sign_loc x hx] with y hy
        exact if_pos (hs.trans hy.symm)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [ms_sign_loc x hx] with y hy
        exact if_neg (fun h => hs (h.trans hy))
  · refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    apply subset_tsupport Φ
    intro h
    exact hx (by simp [msPiece, h])

omit [NumberField K] in
lemma ms_sign_real (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : signSet (mixedEmbedding K (x : K)) = signSet (mixedEmbedding K (y : K)))
    (τ : K →+* ℝ) : 0 < τ (x : K) * τ (y : K) := by
  let φ : K →+* ℂ := Complex.ofRealHom.comp τ
  have hφ : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro t
    change starRingEnd ℂ ((τ t : ℝ) : ℂ) = ((τ t : ℝ) : ℂ)
    simp
  let v := mkReal ⟨φ, hφ⟩
  have hev (a : K) : (mixedEmbedding K a).1 v = τ a := by
    rw [mixedEmbedding_apply_isReal]
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, show v.1 = InfinitePlace.mk φ from rfl, embedding_mk_eq_of_isReal hφ]
    rfl
  have he : (mixedEmbedding K (x : K)).1 v ≤ 0 ↔ (mixedEmbedding K (y : K)).1 v ≤ 0 :=
    Set.ext_iff.mp hs v
  rw [hev, hev] at he
  have hx' : τ (x : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hx
  have hy' : τ (y : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hy
  rcases lt_or_gt_of_ne hx' with h | h
  · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (he.mp h.le) hy')
  · exact mul_pos h (lt_of_not_ge (mt he.mpr h.not_ge))
end Signs

section Weights
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

/-- On principal ideals the finite modulus and the signs at real places
determine the character. Extend by zero on pairs with no representative. -/
lemma ms_weights (f : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) → ℂ)
    (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hc : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y})) :
    ∃ W : msSigns K → (𝓞 K) → ℂ, (∀ s x, ‖W s x‖ ≤ 1) ∧
      (∀ s x a, a ∈ f → W s (x+a) = W s x) ∧
      ∀ x : 𝓞 K, x ≠ 0 → W (signSet (mixedEmbedding K (x : K))) x = χ (Ideal.span {x}) := by
  let ρ := Ideal.Quotient.mk f
  have h (s : msSigns K) (r : 𝓞 K ⧸ f) :
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x : 𝓞 K, x ≠ 0 → ρ x = r →
        signSet (mixedEmbedding K (x : K)) = s → c = χ (Ideal.span {x}) := by
    by_cases hp : ∃ x : 𝓞 K, x ≠ 0 ∧ ρ x = r ∧ signSet (mixedEmbedding K (x : K)) = s
    · obtain ⟨x, hx, hxr, hxs⟩ := hp
      refine ⟨χ (Ideal.span {x}), hb _, fun y hy hyr hys => ?_⟩
      exact hc x y hx hy (Ideal.Quotient.eq.mp (hxr.trans hyr.symm))
        (ms_sign_real x y hx hy (hxs.trans hys.symm))
    · exact ⟨0, by simp, fun x hx hr hs => (hp ⟨x, hx, hr, hs⟩).elim⟩
  choose g hg using h
  refine ⟨fun s x => g s (ρ x), fun s x => (hg s _).1, ?_,
    fun x hx => (hg _ _).2 x hx rfl rfl⟩
  intro s x a ha
  have h0 : ρ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  change g s (ρ (x+a)) = g s (ρ x)
  rw [map_add, h0, add_zero]

end Weights

section Faces
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_tile_faces (J : Ideal (𝓞 K)) (W : msSigns K → 𝓞 K → ℂ) (χ : Ideal (𝓞 K) → ℂ)
    (he : ∀ x : 𝓞 K, x ≠ 0 → W (signSet (mixedEmbedding K (x : K))) x = χ (Ideal.span {x}))
    (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (u : ℝ) (hu : 0 < u) :
    (∑ s : msSigns K, msTile J (W s) (msPiece Φ s) u) =
      msTile J (fun x => χ (Ideal.span {x})) Φ u := by
  let H (s : msSigns K) (x : 𝓞 K) :=
    (if x ∈ J then W s x else 0) * msPiece Φ s (u • mixedEmbedding K (x : K))
  have h (s : msSigns K) (_ : s ∈ Finset.univ) : Summable (H s) :=
    ms_tile_summable _ _ (ms_piece_smooth Φ hΦ hc hz s).2 _ hu
  unfold msTile
  rw [← Summable.tsum_finsetSum h]
  refine tsum_congr fun x => ?_
  by_cases hx : x = 0
  · have h0 : Φ 0 = 0 := (hz 0 (by simp)).self_of_nhds
    simp [H, hx, msPiece, h0]
  · let s := signSet (mixedEmbedding K (x : K))
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp only [H, msPiece, ms_sign_smul _ _ hu, s, if_true, he x hx]
    · intro b _ hb
      simp [H, msPiece, ms_sign_smul _ _ hu, show b ≠ signSet (mixedEmbedding K (x : K)) from hb]

lemma ms_character_rapid (A J f : Ideal (𝓞 K)) (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f)
    (χ : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hres : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y}))
    (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (k : ℕ) :
    (fun u => msTile J (fun x => χ (Ideal.span {x})) Φ u -
      (Ideal.absNorm A : ℂ) * msTile (A*J) (fun x => χ (Ideal.span {x})) Φ u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨W, hw, hp, he⟩ := ms_weights f χ hb hres
  have h (s : msSigns K) (_ : s ∈ Finset.univ) :=
    ms_tile_rapid A J f hA hJ ha (W s) (msPiece Φ s) (hw s) (hp s)
      (ms_piece_smooth Φ hΦ hc hz s).1 (ms_piece_smooth Φ hΦ hc hz s).2 k
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ms_tile_faces J W χ he Φ hΦ hc hz u hu,
    ms_tile_faces (A*J) W χ he Φ hΦ hc hz u hu]

end Faces

/-! ## Smooth partition over the units -/

lemma ms_cone (K : Type) [Field K] [NumberField K] :
    ∃ q : mixedEmbedding.mixedSpace K → ℝ,
      ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ (∀ x, 0 ≤ q x) ∧
      ∀ x : mixedEmbedding.mixedSpace K, mixedEmbedding.norm x ≠ 0 →
        mixedEmbedding.norm x < 1 → ∃ u : (𝓞 K)ˣ, 0 < q (u • x) := by
  obtain ⟨R, hR⟩ := (mixedEmbedding.fundamentalCone.isBounded_normLeOne K).subset_ball
    (0 : mixedEmbedding.mixedSpace K)
  have ho : IsOpen (Metric.ball (0 : mixedEmbedding.mixedSpace K) R) := Metric.isOpen_ball
  obtain ⟨q, hqs, hqd, hqr⟩ :
      ∃ q : mixedEmbedding.mixedSpace K → ℝ, Function.support q = Metric.ball 0 R ∧
        ContDiff ℝ ∞ q ∧ Set.range q ⊆ Set.Icc 0 1 :=
    ho.exists_contDiff_support_eq
  have hqc : HasCompactSupport q := by
    rw [hasCompactSupport_def, hqs]
    exact Metric.isBounded_ball.isCompact_closure
  have hqn (x : mixedEmbedding.mixedSpace K) : 0 ≤ q x := (hqr (Set.mem_range_self x)).1
  refine ⟨q, hqd, hqc, hqn, ?_⟩
  intro x hx hx1
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hx
  have hmem : u • x ∈ Function.support q := by
    rw [hqs]
    apply hR
    rw [mixedEmbedding.fundamentalCone.mem_normLeOne, mixedEmbedding.norm_unit_smul]
    exact ⟨hu, hx1.le⟩
  exact ⟨u, lt_of_le_of_ne (hqn _) (Function.mem_support.mp hmem).symm⟩

open NumberField.mixedEmbedding in
lemma ms_unit_local (K : Type) [Field K] [NumberField K] (q : mixedEmbedding.mixedSpace K → ℝ)
    (hc : HasCompactSupport q) (x : mixedEmbedding.mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ∃ S : Finset (𝓞 K)ˣ, ∀ᶠ y in 𝓝 x, ∀ u : (𝓞 K)ˣ, u ∉ S → q (u • y) = 0 := by
  have ht : IsCompact (tsupport q) := hc
  obtain ⟨C, hC⟩ := ht.isBounded.exists_norm_le
  have hp (w : InfinitePlace K) : 0 < normAtPlace w x :=
    lt_of_le_of_ne (normAtPlace_nonneg w x) (mixedEmbedding.norm_ne_zero_iff.mp hx w).symm
  have hnear : ∀ᶠ y in 𝓝 x, ∀ w : InfinitePlace K, normAtPlace w x / 2 < normAtPlace w y := by
    refine Filter.eventually_all.mpr fun w => ?_
    exact ((continuous_normAtPlace w).tendsto x).eventually
      (eventually_gt_nhds (half_lt_self (hp w)))
  let bound := fun w : InfinitePlace K => C / (normAtPlace w x / 2)
  let R := Finset.univ.sup' Finset.univ_nonempty bound
  have hS := (ms_int_finite K R).preimage (f := fun u : (𝓞 K)ˣ => (u : 𝓞 K))
    _root_.Units.val_injective.injOn
  refine ⟨hS.toFinset, ?_⟩
  filter_upwards [hnear] with y hy
  intro u hu
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  apply hu
  apply hS.mem_toFinset.mpr
  change ‖mixedEmbedding K (u : K)‖ ≤ R
  rw [norm_eq_sup'_normAtPlace]
  refine (Finset.sup'_le_iff _ _).mpr fun w hw => ?_
  refine le_trans ?_ (Finset.le_sup' bound hw)
  refine (le_div_iff₀ (half_pos (hp w))).mpr ?_
  calc
    normAtPlace w (mixedEmbedding K (u : K)) * (normAtPlace w x / 2)
        ≤ normAtPlace w (mixedEmbedding K (u : K)) * normAtPlace w y :=
      mul_le_mul_of_nonneg_left (hy w).le (normAtPlace_nonneg _ _)
    _ = normAtPlace w (u • y) := by rw [unitSMul_smul, map_mul]
    _ ≤ ‖u • y‖ := by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v => normAtPlace v (u • y)) hw
    _ ≤ C := hC _ hmem

section Archimedean
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

def msDen (q : mixedSpace K → ℝ) (x : mixedSpace K) := ∑' u : (𝓞 K)ˣ, q (u • x)

lemma ms_den_smooth (q : mixedSpace K → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ (msDen q) x := by
  obtain ⟨S, hS⟩ := ms_unit_local K q hc x hx
  have h : ContDiff ℝ ∞ (fun y => ∑ u ∈ S, q (u • y)) := by
    refine ContDiff.sum fun u _ => hq.comp ?_
    exact (contDiff_const (c := mixedEmbedding K (u : K))).mul contDiff_id
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hS] with y hy
  exact tsum_eq_sum hy

omit [NumberField K] in
lemma ms_den_invariant (q : mixedSpace K → ℝ) (x : mixedSpace K) (v : (𝓞 K)ˣ) :
    msDen q (v • x) = msDen q x := by
  unfold msDen
  simp_rw [← mul_smul]
  exact (Equiv.mulRight v).tsum_eq (fun u => q (u • x))

lemma ms_den_pos (q : mixedSpace K → ℝ) (hc : HasCompactSupport q)
    (hn : ∀ x, 0 ≤ q x) (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0)
    (h : ∃ u : (𝓞 K)ˣ, 0 < q (u • x)) : 0 < msDen q x := by
  obtain ⟨S, hS⟩ := ms_unit_local K q hc x hx
  obtain ⟨u, hu⟩ := h
  exact (summable_of_ne_finset_zero (s := S) hS.self_of_nhds).tsum_pos (fun v => hn _) u hu

/-- Distribute the value of the bump over all choices of generator.
The denominator only needs to be smooth where the bump can be nonzero. -/
lemma ms_partition (K : Type) [Field K] [NumberField K] (B : ℝ → ℂ)
    (hB : ContDiff ℝ ∞ B) (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) :
    ∃ Φ : mixedSpace K → ℂ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      (∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) ∧
      ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
        ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x) := by
  obtain ⟨q, hq, hc, hn, he⟩ := ms_cone K
  let Φ (x : mixedSpace K) := (q x : ℂ) * (B (mixedEmbedding.norm x) / (msDen q x : ℂ))
  have hz (x : mixedSpace K) (hx : mixedEmbedding.norm x ∉ tsupport B) :
      ∀ᶠ y in 𝓝 x, Φ y = 0 := by
    filter_upwards [((mixedEmbedding.continuous_norm K).tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    change B (mixedEmbedding.norm y) = 0 at hy
    simp only [Φ, hy, zero_div, mul_zero]
  have hd (x : mixedSpace K) (hx : mixedEmbedding.norm x ∈ tsupport B) :
      (msDen q x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ms_den_pos q hc hn x (hbs hx).1.ne'
      (he x (hbs hx).1.ne' (hbs hx).2)).ne'
  refine ⟨Φ, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : mixedEmbedding.norm x ∈ tsupport B
    · have h0 := (hbs hx).1.ne'
      have hcast : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      simp only [Φ, div_eq_mul_inv]
      exact (hcast.comp hq).contDiffAt.mul ((hB.contDiffAt.comp x (ms_norm_smooth K x h0)).mul
        ((hcast.contDiffAt.comp x (ms_den_smooth q hq hc x h0)).inv (hd x hx)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hz x hx)
  · refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    apply subset_tsupport q
    change q x ≠ 0
    intro h
    exact hx (by simp [Φ, h])
  · intro x hx
    exact hz x (fun ht => (hbs ht).1.ne' hx)
  · intro x hx
    simp only [Φ, ms_den_invariant, norm_unit_smul, tsum_mul_right, ← Complex.ofReal_tsum]
    by_cases hs : mixedEmbedding.norm x ∈ tsupport B
    · exact mul_div_cancel₀ _ (hd x hs)
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_div, mul_zero]

end Archimedean

/-! ## Ray characters and ideal classes -/

lemma ms_residue (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hz : ∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
      χ (Ideal.span {α}) = 1)
    (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x-y ∈ f)
    (hs : ∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) :
    χ (Ideal.span {x}) = χ (Ideal.span {y}) := by
  let ρ := Ideal.Quotient.mk f
  have he : ρ x = ρ y := Ideal.Quotient.eq.mpr hxy
  by_cases hu : IsUnit (ρ x)
  · let : Finite (𝓞 K ⧸ f) := f.finiteQuotientOfFreeOfNeBot hf
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos hu.unit).ne'
    have hp : ρ x ^ (n+1) = 1 := by
      have h := Units.ext_iff.mp (pow_orderOf_eq_one hu.unit)
      rw [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one, hn] at h
      exact h
    -- Multiplication by z makes both generators totally positive and congruent to one.
    let z := (x ^ n)^2 * x
    have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero 2 (pow_ne_zero n hx)) hx
    have hzx : ρ (z*x) = 1 := by
      have h : z*x = (x^(n+1))^2 := by
        unfold z
        rw [pow_succ]
        ring
      rw [h, map_pow, map_pow, hp, one_pow]
    have hzy : ρ (z*y) = 1 := by rw [map_mul, ← he, ← map_mul, hzx]
    have hxτ (τ : K →+* ℝ) : τ (x : K) ≠ 0 := left_ne_zero_of_mul (hs τ).ne'
    have hmul (t : 𝓞 K) (ht : t ≠ 0) (ht1 : ρ (z*t) = 1)
        (hst : ∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (t : K)) :
        χ (Ideal.span {z}) * χ (Ideal.span {t}) = 1 := by
      rw [← hm, Ideal.span_singleton_mul_span_singleton]
      apply hr _ (mul_ne_zero hz0 ht)
      · exact Ideal.Quotient.eq.mp (ht1.trans (map_one ρ).symm)
      · intro τ
        change 0 < τ (algebraMap (𝓞 K) K (z*t))
        simp only [z, map_mul, map_pow, mul_assoc]
        exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero n (hxτ τ))) (hst τ)
    have h1 := hmul x hx hzx (fun τ => by rw [← sq]; exact sq_pos_of_ne_zero (hxτ τ))
    have h2 := hmul y hy hzy hs
    have hne : χ (Ideal.span {z}) ≠ 0 := by
      intro h
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  · have hzero (t : 𝓞 K) (ht : ρ x = ρ t) : χ (Ideal.span {t}) = 0 := by
      apply hz
      intro hc
      obtain ⟨a, ha, b, hb, hab⟩ := hc.exists
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
      apply hu
      rw [ht]
      refine isUnit_iff_exists_inv.mpr ⟨ρ u, ?_⟩
      have hb0 : ρ b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      have h := congrArg ρ hab
      rwa [map_add, map_mul, hb0, add_zero, map_one] at h
    exact (hzero x rfl).trans (hzero y he).symm

lemma ms_classes (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    ∃ S : Finset (Ideal (𝓞 K))⁰, (∀ J ∈ S, IsCoprime J.1 f) ∧
      ∀ I : (Ideal (𝓞 K))⁰, IsCoprime I.1 f →
        ∃! J, J ∈ S ∧ Submodule.IsPrincipal ((I*J : (Ideal (𝓞 K))⁰).1) := by
  let C := {c : ClassGroup (𝓞 K) // ∃ J : (Ideal (𝓞 K))⁰,
    IsCoprime J.1 f ∧ ClassGroup.mk0 J = c}
  let : Fintype C := Fintype.ofFinite C
  let rep (c : C) : (Ideal (𝓞 K))⁰ := Classical.choose c.2
  have hrep (c : C) : IsCoprime (rep c).1 f ∧ ClassGroup.mk0 (rep c) = c.1 :=
    Classical.choose_spec c.2
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro J hJ
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hJ
    exact (hrep c).1
  intro I hi
  -- The inverse class is represented by a power of I, still coprime to f.
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (ClassGroup.mk0 I)).ne'
  change orderOf (ClassGroup.mk0 I) = n + 1 at hn
  have hpow : ClassGroup.mk0 I * ClassGroup.mk0 (I ^ n) = 1 := by
    rw [map_pow, ← pow_succ', ← hn, pow_orderOf_eq_one]
  have hcop : IsCoprime (I ^ n : (Ideal (𝓞 K))⁰).1 f := by
    change IsCoprime (I.1 ^ n) f
    exact hi.pow_left
  let c : C := ⟨ClassGroup.mk0 (I ^ n), I ^ n, hcop, rfl⟩
  have hprincipal (d : C) : Submodule.IsPrincipal ((I * rep d : (Ideal (𝓞 K))⁰).1) ↔
      ClassGroup.mk0 I * d.1 = 1 := by
    rw [← (hrep d).2, ← map_mul]
    exact (ClassGroup.mk0_eq_one_iff (I * rep d).2).symm
  have hc : ClassGroup.mk0 I * c.1 = 1 := hpow
  refine ⟨rep c, ⟨Finset.mem_image_of_mem rep (Finset.mem_univ c),
    (hprincipal c).mpr hc⟩, ?_⟩
  rintro J ⟨hJ, hp⟩
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hJ
  have hed : d.1 = c.1 := mul_left_cancel (((hprincipal d).mp hp).trans hc.symm)
  exact congrArg rep (Subtype.ext hed)

/-! ## From generators to ideals -/

lemma ms_scaled_norm (K : Type) [Field K] [NumberField K]
    (I J : (Ideal (𝓞 K))⁰) (x : 𝓞 K) (hx : Ideal.span {x} = I.1 * J.1)
    (t : ℝ) (ht : 0 < t) :
    mixedEmbedding.norm (((t / (Ideal.absNorm J.1 : ℝ)) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) •
      mixedEmbedding K (x : K)) = (Ideal.absNorm I.1 : ℝ) * t := by
  have hJ : 0 < (Ideal.absNorm J.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hq := (div_pos ht hJ).le
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hn : mixedEmbedding.norm (mixedEmbedding K (x : K)) =
      (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
      Int.cast_abs, Algebra.coe_norm_int, mixedEmbedding.norm_eq_norm]
  rw [mixedEmbedding.norm_smul, abs_of_nonneg (Real.rpow_nonneg hq _),
    Real.rpow_inv_natCast_pow hq hd, hn, hx, map_mul, Nat.cast_mul, mul_left_comm,
    div_mul_cancel₀ _ hJ.ne']

lemma ms_orbit (K : Type) [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0)
    (g : 𝓞 K → ℂ) :
    (∑' y : {y : 𝓞 K // Ideal.span {y} = Ideal.span {x}}, g y.val) =
      ∑' u : (𝓞 K)ˣ, g (u.val * x) := by
  let e : (𝓞 K)ˣ → {y : 𝓞 K // Ideal.span {y} = Ideal.span {x}} := fun u =>
    ⟨u.val * x, Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left x u.val u.isUnit)⟩
  have he : Function.Bijective e := by
    constructor
    · intro u v huv
      have h : u.val * x = v.val * x := congrArg Subtype.val huv
      exact Units.ext (mul_right_cancel₀ hx h)
    · intro y
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp y.property.symm
      refine ⟨u, Subtype.ext ?_⟩
      change u.val * x = y.val
      rw [mul_comm]
      exact hu
  exact ((Equiv.ofBijective e he).tsum_eq (fun y => g y.val)).symm

lemma ms_orbit_smul (K : Type) [Field K] [NumberField K] (u : (𝓞 K)ˣ) (x : 𝓞 K)
    (v : ℝ) :
    v • mixedEmbedding K ((u.val * x : 𝓞 K) : K) =
      u • (v • mixedEmbedding K (x : K)) := by
  change v • mixedEmbedding K ((u : K) * (x : K)) =
    mixedEmbedding K (u : K) * (v • mixedEmbedding K (x : K))
  rw [map_mul, mul_smul_comm]

section PrincipalFibres
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_fibres (J : (Ideal (𝓞 K))⁰) (g : 𝓞 K → ℂ) (hg : Summable g)
    (h0 : g 0 = 0) (hs : ∀ x, g x ≠ 0 → x ∈ J.1) :
    (∑' x, g x) =
      ∑' I : (Ideal (𝓞 K))⁰, ∑' y : {y : 𝓞 K // Ideal.span {y} = I.1 * J.1}, g y.val := by
  let π (x : 𝓞 K) := Ideal.span {x}
  let G (M : Ideal (𝓞 K)) := ∑' y : {y // π y = M}, g y.val
  let e (I : (Ideal (𝓞 K))⁰) := I.1 * J.1
  have hJ := nonZeroDivisors.ne_zero J.2
  have he : Function.Injective e := fun _ _ h => Subtype.ext (mul_right_cancel₀ hJ h)
  have hsup : Function.support G ⊆ Set.range e := by
    intro M hM
    obtain ⟨x, hx⟩ : ∃ x : {y // π y = M}, g x.val ≠ 0 := by
      by_contra! h
      exact hM (by simp [G, h])
    have hnx : x.val ≠ 0 := fun h => hx (h ▸ h0)
    have hm : M ≠ 0 := by
      rw [← x.property, Ideal.zero_eq_bot]
      exact Ideal.span_singleton_eq_bot.not.mpr hnx
    have hd : J.1 ∣ M := by
      rw [← x.property, Ideal.dvd_iff_le]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (hs x.val hx)
    obtain ⟨I, hI⟩ := hd
    have hi : I ≠ 0 := fun h => hm (by rw [hI, h, mul_zero])
    exact ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩, (mul_comm I J.1).trans hI.symm⟩
  exact ((hg.hasSum.tsum_fiberwise π).tsum_eq).symm.trans (he.tsum_eq hsup).symm

def msScale (J : (Ideal (𝓞 K))⁰) (t : ℝ) :=
  (t / (Ideal.absNorm J.1 : ℝ)) ^ ((Module.finrank ℚ K : ℝ)⁻¹)

lemma ms_scale_pos (J : (Ideal (𝓞 K))⁰) (t : ℝ) (ht : 0 < t) : 0 < msScale J t :=
  Real.rpow_pos_of_pos (div_pos ht (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J))) _

def msClassSum (J : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) → ℂ) (B : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' I : (Ideal (𝓞 K))⁰, if Submodule.IsPrincipal (I.1 * J.1) then
    χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) else 0

lemma ms_tile_eq (J : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (B : ℝ → ℂ) (Φ : mixedSpace K → ℂ) (hc : HasCompactSupport Φ)
    (hz : Φ 0 = 0) (he : ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x))
    (t : ℝ) (ht : 0 < t) :
    msTile J.1 (fun x => χ (Ideal.span {x})) Φ (msScale J t) = χ J.1 * msClassSum J χ B t := by
  let g (x : 𝓞 K) := (if x ∈ J.1 then χ (Ideal.span {x}) else 0) *
    Φ (msScale J t • mixedEmbedding K (x : K))
  have hg : Summable g := ms_tile_summable _ _ hc _ (ms_scale_pos J t ht)
  have hs (x : 𝓞 K) (h : g x ≠ 0) : x ∈ J.1 := by
    by_contra h'
    exact h (by simp [g, h'])
  change (∑' x, g x) = _
  rw [ms_fibres J g hg (by simp [g, hz]) hs, msClassSum, ← tsum_mul_left]
  refine tsum_congr fun I => ?_
  by_cases hp : Submodule.IsPrincipal (I.1 * J.1)
  · rw [if_pos hp]
    obtain ⟨x, hx⟩ := (Submodule.isPrincipal_iff _).mp hp
    change I.1 * J.1 = Ideal.span {x} at hx
    have hne : x ≠ 0 := by
      intro h
      have hm0 := nonZeroDivisors.ne_zero (I*J).2
      exact hm0 (hx.trans ((Ideal.span_singleton_eq_bot.mpr h).trans Ideal.zero_eq_bot.symm))
    rw [hx, ms_orbit K x hne g]
    have hn : mixedEmbedding.norm (msScale J t • mixedEmbedding K (x : K)) =
        (Ideal.absNorm I.1 : ℝ)*t := ms_scaled_norm K I J x hx.symm t ht
    have hpos : 0 < (Ideal.absNorm I.1 : ℝ)*t :=
      mul_pos (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)) ht
    have hB := he _ ((hpos.trans_eq hn.symm).ne')
    rw [hn] at hB
    rw [← hB, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro u
    have heq : Ideal.span {u.val*x} = I.1*J.1 := by
      rw [hx, Ideal.span_singleton_eq_span_singleton]
      exact associated_unit_mul_left x u.val u.isUnit
    have hmem : u.val*x ∈ J.1 := by
      rw [← Ideal.span_singleton_le_iff_mem, heq]
      exact Ideal.mul_le_right
    unfold g
    rw [if_pos hmem, heq, hm, ms_orbit_smul]
    ring
  · rw [if_neg hp, mul_zero]
    have : IsEmpty {y : 𝓞 K // Ideal.span {y} = I.1 * J.1} :=
      ⟨fun y => hp ((Submodule.isPrincipal_iff _).mpr ⟨y.1,y.2.symm⟩)⟩
    exact tsum_empty

end PrincipalFibres

/-! ## Assembly of the smoothed series -/

section Assembly
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_sum_classes (f : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) → ℂ)
    (hz : ∀ I, ¬ IsCoprime I f → χ I = 0) (B : ℝ → ℂ)
    (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) (S : Finset (Ideal (𝓞 K))⁰)
    (hs : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime I.1 f →
      ∃! J, J ∈ S ∧ Submodule.IsPrincipal ((I*J : (Ideal (𝓞 K))⁰).1))
    (A : (Ideal (𝓞 K))⁰) (ha : IsCoprime A.1 f) (t : ℝ) (ht : 0 < t) :
    (∑ J ∈ S, msClassSum (A*J) χ B t) =
      ∑' I : (Ideal (𝓞 K))⁰, χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) := by
  let H (J I : (Ideal (𝓞 K))⁰) :=
    if Submodule.IsPrincipal (I.1 * (A*J : (Ideal (𝓞 K))⁰).1)
      then χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) else 0
  have hsum (J : (Ideal (𝓞 K))⁰) (_ : J ∈ S) : Summable (H J) := by
    refine summable_of_ne_finset_zero (s := (ms_absfinite K (1/t)).toFinset) ?_
    intro I hi
    have he : B ((Ideal.absNorm I.1 : ℝ)*t) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hi ?_
      exact (ms_absfinite K (1/t)).mem_toFinset.mpr ((le_div_iff₀ ht).mpr (hbs h).2.le)
    simp [H, he]
  change (∑ J ∈ S, ∑' I, H J I) = _
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun I => ?_
  by_cases hi : IsCoprime I.1 f
  · obtain ⟨J, ⟨hj, hpr⟩, huniq⟩ := hs (I*A) (hi.mul_left ha)
    rw [Finset.sum_eq_single_of_mem J hj]
    · unfold H
      exact if_pos (by rw [mul_assoc] at hpr; exact hpr)
    · intro L hl hne
      unfold H
      refine if_neg fun h => hne (huniq L ⟨hl, ?_⟩)
      rw [mul_assoc]
      exact h
  · simp [H, hz I.1 hi]

lemma ms_scale_mul (A J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    msScale (A*J) ((Ideal.absNorm A.1 : ℝ)*t) = msScale J t := by
  have hn : (Ideal.absNorm A.1 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)).ne'
  simp only [msScale, Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_div_mul_left _ _ hn]

lemma ms_class_rapid (A J : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K)) (ha : IsCoprime A.1 f)
    (χ : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖χ I‖ ≤ 1) (hJ : χ J.1 ≠ 0)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hres : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y}))
    (B : ℝ → ℂ) (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0)
    (he : ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x)) (k : ℕ) :
    (fun t => msClassSum J χ B t -
      (((Ideal.absNorm A.1 : ℝ) : ℂ) * χ A.1) * msClassSum (A*J) χ B ((Ideal.absNorm A.1 : ℝ)*t))
      =O[𝓝[>] (0 : ℝ)] fun t => t ^ k := by
  have h := ms_character_rapid A.1 J.1 f (nonZeroDivisors.ne_zero A.2)
    (nonZeroDivisors.ne_zero J.2) ha χ hb hres Φ hΦ hc hz
  have ht := ms_scale (Module.finrank ℚ K) Module.finrank_pos (Ideal.absNorm J.1 : ℝ)
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)) _ h k
  apply (isBigO_const_mul_left_iff hJ).mp
  refine ht.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h0 : Φ 0 = 0 := (hz 0 (by simp)).self_of_nhds
  have hA : 0 < (Ideal.absNorm A.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have h1 := ms_tile_eq J χ hm B Φ hc h0 he t ht'
  have h2 := ms_tile_eq (A*J) χ hm B Φ hc h0 he _ (mul_pos hA (show 0 < t from ht'))
  rw [ms_scale_mul, Submonoid.coe_mul, hm] at h2
  change msTile J.1 (fun x => χ (Ideal.span {x})) Φ (msScale J t) -
    (Ideal.absNorm A.1 : ℂ) * msTile (A.1*J.1) (fun x => χ (Ideal.span {x})) Φ (msScale J t) = _
  rw [h1, h2, Complex.ofReal_natCast]
  ring

end Assembly

/-- Killing the sublattice of multiples of an auxiliary ideal removes
the main term for each ideal class separately. -/
lemma ms_decay {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ) (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hz : ∀ I, ¬ IsCoprime I f → χ I = 0)
    (hn : ∀ I, IsCoprime I f → χ I ≠ 0) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
      χ (Ideal.span {α}) = 1) :
    msRapid (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ)) (fun I => χ I.1) := by
  intro A ha B hB _ hbs k
  have hA : IsCoprime A.1 f := of_not_not fun h => ha (hz A.1 h)
  obtain ⟨S, hc, hs⟩ := ms_classes K f
  obtain ⟨Φ, hΦ, hcomp, hzero, he⟩ := ms_partition K B hB hbs
  have h (J : (Ideal (𝓞 K))⁰) (hj : J ∈ S) :=
    ms_class_rapid A J f hA χ hb (hn J.1 (hc J hj)) hm (ms_residue K f hf χ hm hz hr)
      B Φ hΦ hcomp hzero he k
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have hnorm : 0 < (Ideal.absNorm A.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have h1 := ms_sum_classes f χ hz B hbs S hs 1 (by change IsCoprime (1 : Ideal (𝓞 K)) f; exact isCoprime_one_left) t hpos
  simp only [one_mul] at h1
  have h2 := ms_sum_classes f χ hz B hbs S hs A hA _ (mul_pos hnorm hpos)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  rfl

theorem ms_continuation : Regularised := by
  intro K _ _ f hf χ _ hm hz horder hr hsum
  obtain ⟨n, hn, he⟩ := horder
  have h1 (I : Ideal (𝓞 K)) (hi : IsCoprime I f) : ‖χ I‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (he I hi) hn.ne'
  have hne (I : Ideal (𝓞 K)) (hi : IsCoprime I f) : χ I ≠ 0 :=
    norm_ne_zero_iff.mp ((h1 I hi).trans_ne one_ne_zero)
  have hb (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
    by_cases hi : IsCoprime I f
    · exact (h1 I hi).le
    · simp [hz I hi]
  let q := fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ)
  let c := fun I : (Ideal (𝓞 K))⁰ => χ I.1
  have hq (I : (Ideal (𝓞 K))⁰) : 1 ≤ q I := by
    unfold q
    exact_mod_cast Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hc (z : ℂ) : ∃ j, 1 < q j ∧ c j = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (q j) : ℂ) * (1-z)) ≠ 1) := by
    obtain ⟨j, hj, _, hχ, h⟩ := ms_choose K f hf χ hz hr z
    exact ⟨j, hj, hχ, h⟩
  obtain ⟨F, hF, hf0, hFs⟩ := ms_regular q c hq (ms_absfinite K) (fun I => hb I.1) hsum
    (ms_decay f hf χ hm hz hne hb hr) hc
  refine ⟨F, hF, ?_, hFs⟩
  rintro ⟨I, hi, hcop, hχ⟩
  exact hf0 ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩, hne I hcop, hχ⟩

end Smoothing

open UniqueFactorizationMonoid

/-! ## Counting prime ideals -/

abbrev RP (K : Type) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsMaximal}
abbrev rn {K : Type} [Field K] [NumberField K] (P : RP K) := Ideal.absNorm P.1

lemma ray_norm_ge {K : Type} [Field K] [NumberField K] (P : RP K) : 2 ≤ rn P := by
  haveI : P.1.IsMaximal := P.2
  obtain ⟨p,n,hn,_,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change 2 ≤ Ideal.absNorm P.1
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hn.ne' p)

lemma ray_pos {K : Type} [Field K] [NumberField K] (P : RP K) : 0 < rn P :=
  Nat.lt_of_lt_of_le (by decide) (ray_norm_ge P)

private lemma ray_fiber_prime {K : Type} [Field K] [NumberField K] (P : RP K) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P.1 ∧ p ≤ rn P ∧
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p, e, he, hmem, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change rn P = p ^ e at hnorm
  refine ⟨p, hp, hmem, ?_, ?_⟩
  · rw [hnorm]
    exact Nat.le_self_pow he.ne' p
  · intro hn
    have he1 : e ≠ 1 := by
      intro heq
      apply hn
      rwa [hnorm, heq, pow_one]
    rw [hnorm]
    exact Nat.pow_le_pow_right hp.pos (by omega)

-- A product of distinct maximal ideals containing p divides the principal ideal (p).
private lemma ray_fiber_size {K : Type} [Field K] [NumberField K]
    (v : Finset (RP K)) (p : ℕ) (hp : p.Prime)
    (hm : ∀ P ∈ v, (p : 𝓞 K) ∈ P.1) (hl : ∀ P ∈ v, p ≤ rn P) :
    v.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hd : (∏ P ∈ v, P.1) ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P _ Q _ hne
      letI : P.1.IsMaximal := P.2
      letI : Q.1.IsMaximal := Q.2
      exact Ideal.isCoprime_of_isMaximal (fun he => hne (Subtype.ext he))
    · intro P hP
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hm P hP))
  have hn := map_dvd Ideal.absNorm hd
  rw [map_prod, Ideal.absNorm_span_natCast] at hn
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  calc
    p ^ v.card = ∏ _P ∈ v, p := by rw [Finset.prod_const]
    _ ≤ ∏ P ∈ v, rn P := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hl
    _ ≤ p ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd (pow_pos hp.pos _) hn

private lemma ray_fiber_majorant {K : Type} [Field K] [NumberField K]
    (f : RP K → ℝ) (g : ℕ → ℝ) (hf : ∀ P, 0 ≤ f P) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g)
    (hbound : ∀ (P : RP K) (p : ℕ), p.Prime → p ≤ rn P →
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) → f P ≤ g p) : Summable f := by
  choose p hp using ray_fiber_prime (K := K)
  let d := Module.finrank ℤ (𝓞 K)
  refine summable_of_sum_le (c := ∑' n : ℕ, (d : ℝ) * g n) hf ?_
  intro u
  have hu : ∀ P ∈ u, p P ∈ u.image p := fun _ hP => Finset.mem_image_of_mem p hP
  rw [← Finset.sum_fiberwise_of_maps_to hu f]
  refine le_trans (Finset.sum_le_sum ?_) ((hs.mul_left (d : ℝ)).sum_le_tsum
    (u.image p) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (hg n)))
  intro q hq
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hq
  let v := u.filter fun P => p P = p Q
  have he (P : RP K) (hP : P ∈ v) : p P = p Q := (Finset.mem_filter.mp hP).2
  have hv : v.card ≤ d := by
    refine ray_fiber_size v (p Q) (hp Q).1 ?_ ?_
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.1
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.2.1
  calc
    ∑ P ∈ v, f P ≤ ∑ _P ∈ v, g (p Q) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← he P hP]
      exact hbound P (p P) (hp P).1 (hp P).2.2.1 (hp P).2.2.2
    _ = (v.card : ℝ) * g (p Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * g (p Q) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (hg _)

lemma ray_ps (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun P : RP K => (rn P : ℝ) ^ (-s)) := by
  refine ray_fiber_majorant (K := K) (fun P => (rn P : ℝ) ^ (-s))
    (fun n : ℕ => (n : ℝ) ^ (-s))
    (fun _ => by positivity) (fun _ => by positivity)
    (Real.summable_nat_rpow.mpr (neg_lt_neg hs)) ?_
  intro P p hp hl _
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hl)
    (neg_nonpos.mpr (zero_le_one.trans hs.le))

lemma ray_composite (K : Type) [Field K] [NumberField K] :
    Summable (fun P : RP K => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  refine ray_fiber_majorant (K := K)
    (fun P => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹)
    (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)
    ?_ (fun _ => by positivity) (Real.summable_nat_pow_inv.mpr (by decide)) ?_
  · intro P
    split
    · exact le_rfl
    · positivity
  · intro P p hp _ hs
    by_cases h : (rn P).Prime
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2) (by exact_mod_cast hs h)

private lemma rayPfinite (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {P : RP K | rn P ≤ X}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).preimage
    (show Function.Injective (fun P : RP K => P.1) from Subtype.val_injective).injOn

lemma ray_exclusions (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K))
    (hf : f ≠ ⊥) (m : ℕ) (hm : m ≠ 0) :
    Summable (fun P : RP K =>
      if (rn P).Prime ∧ ¬ rn P ∣ m ∧ IsCoprime P.1 f then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  let X := max m (Ideal.absNorm f)
  let e : RP K → ℝ := fun P => if rn P ≤ X then (rn P : ℝ)⁻¹ else 0
  have he : Summable e := by
    apply summable_of_ne_finset_zero (s := (rayPfinite K X).toFinset)
    intro P hP
    exact if_neg (fun h => hP ((rayPfinite K X).mem_toFinset.mpr h))
  refine Summable.of_nonneg_of_le ?_ ?_ ((ray_composite K).add he)
  · intro P
    split <;> positivity
  intro P
  have he' : 0 ≤ e P := by dsimp [e]; split <;> positivity
  have hP : 0 ≤ (rn P : ℝ)⁻¹ := by positivity
  by_cases hp : (rn P).Prime
  · rw [if_pos hp, zero_add]
    split
    · exact he'
    rename_i hn
    have hx : rn P ≤ X := by
      by_cases hd : rn P ∣ m
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans (le_max_left _ _)
      have hnc : ¬ IsCoprime P.1 f := fun hc => hn ⟨hp,hd,hc⟩
      have hle : f ≤ P.1 := by
        by_contra h
        apply hnc
        apply Ideal.isCoprime_iff_sup_eq.mpr
        exact (Ideal.isMaximal_def.mp P.2).2 _ (lt_of_le_of_ne le_sup_left (fun e => h (le_sup_right.trans e.ge)))
      have hnorm : 0 < Ideal.absNorm f := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hf)
      exact (Nat.le_of_dvd hnorm (Ideal.absNorm_dvd_absNorm_of_le hle)).trans (le_max_right _ _)
    exact le_of_eq (if_pos hx).symm
  · simp only [hp, false_and, if_false]
    exact le_add_of_nonneg_right he'

/-! ## Euler products and the pole at one -/

lemma hecke_sum (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s)) := by
  let C := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, C k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [C, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (C n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ hC zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  unfold LSeriesSummable at hL
  let F := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)
  have hF : Summable F := by
    refine (summable_partition (f := F)
      (s := fun n : ℕ => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun I => ⟨Ideal.absNorm I, rfl, fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · intro n
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · refine hL.norm.congr fun n => ?_
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      trans (∑' _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s))
      · rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC n),
          Complex.ofReal_re, tsum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · simp [hn, Real.zero_rpow (show s ≠ 0 from (zero_lt_one.trans hs).ne')]
        · simp only [if_neg hn, div_eq_mul_inv, C]
      · refine tsum_congr fun I => ?_
        change (n : ℝ) ^ (-s) = (Ideal.absNorm I.1 : ℝ) ^ (-s)
        rw [I.2]
  exact hF.subtype (fun I => I ∈ (Ideal (𝓞 K))⁰)

private def he_sieve {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  if ∀ P ∈ S, ¬ I.1 ≤ P.1 then g I.1 else 0

private lemma he_bound {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) :
    ‖he_sieve g S I‖ ≤ ‖g I.1‖ := by
  unfold he_sieve
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma he_insert {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1))
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal})
    (P : {P : Ideal (𝓞 K) // P.IsMaximal}) (hP : P ∉ S) :
    (∑' I, he_sieve g (insert P S) I) = (1 - g P.1) * (∑' I, he_sieve g S I) := by
  haveI : P.1.IsMaximal := P.2
  have hP0 : P.1 ≠ 0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int P.1
  let t : (Ideal (𝓞 K))⁰ → (Ideal (𝓞 K))⁰ :=
    fun I => ⟨P.1 * I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero hP0 (nonZeroDivisors.coe_ne_zero I))⟩
  have ht : Function.Injective t := by
    intro I J h
    apply Subtype.ext
    exact mul_left_cancel₀ hP0 (congrArg (fun X : (Ideal (𝓞 K))⁰ => X.1) h)
  let f := fun I : (Ideal (𝓞 K))⁰ => he_sieve g S I - he_sieve g (insert P S) I
  have hreindex : (∑' I, f (t I)) = ∑' I, f I := by
    apply ht.tsum_eq (f := f)
    intro I hi
    change f I ≠ 0 at hi
    have hle : I.1 ≤ P.1 := by
      by_contra hn
      apply hi
      simp only [f, he_sieve, Finset.forall_mem_insert, hn, not_false_eq_true,
        true_and, sub_self]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ0 : J ≠ 0 := by
      intro he
      apply nonZeroDivisors.coe_ne_zero I
      rw [hJ, he, mul_zero]
    exact ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ.symm⟩
  have hcomp (I : (Ideal (𝓞 K))⁰) : f (t I) = g P.1 * he_sieve g S I := by
    have hbad : ¬ ∀ Q ∈ insert P S, ¬ (t I).1 ≤ Q.1 := by
      intro h
      exact h P (Finset.mem_insert_self _ _) Ideal.mul_le_left
    have hgood : (∀ Q ∈ S, ¬ (t I).1 ≤ Q.1) ↔ ∀ Q ∈ S, ¬ I.1 ≤ Q.1 := by
      constructor
      · intro h Q hQ hle
        exact h Q hQ (Ideal.mul_le_right.trans hle)
      · intro h Q hQ hle
        change P.1 * I.1 ≤ Q.1 at hle
        rcases Q.2.isPrime.mul_le.mp hle with hle' | hle'
        · have he : P = Q := Subtype.ext (P.2.eq_of_le Q.2.ne_top hle')
          exact hP (he.symm ▸ hQ)
        · exact h Q hQ hle'
    simp only [f, he_sieve, if_neg hbad, sub_zero, hgood]
    split
    · exact hm _ _
    · rw [mul_zero]
  have hsum (T : Finset {Q : Ideal (𝓞 K) // Q.IsMaximal}) : Summable (he_sieve g T) :=
    Summable.of_norm_bounded (summable_norm_iff.mpr hs) (he_bound g T)
  have he : (∑' I, he_sieve g S I) - (∑' I, he_sieve g (insert P S) I) =
      g P.1 * (∑' I, he_sieve g S I) := by
    rw [← (hsum S).tsum_sub (hsum (insert P S)), ← tsum_mul_left]
    exact hreindex.symm.trans (tsum_congr hcomp)
  linear_combination -he

private lemma he_limit {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    Tendsto (fun S => ∑' I, he_sieve g S I) atTop (𝓝 1) := by
  let F := fun I : (Ideal (𝓞 K))⁰ => if I = 1 then (1 : ℂ) else 0
  have hF : (∑' I, F I) = 1 := by simp [F]
  rw [← hF]
  refine tendsto_tsum_of_dominated_convergence (f := he_sieve g) (g := F)
    (summable_norm_iff.mpr hs) ?_ (Eventually.of_forall (he_bound g))
  intro I
  apply tendsto_const_nhds.congr'
  by_cases hi : I = 1
  · subst I
    refine Eventually.of_forall fun S => ?_
    have hone : ∀ P ∈ S, ¬ (1 : (Ideal (𝓞 K))⁰).1 ≤ P.1 := by
      intro P _ h
      change (1 : Ideal (𝓞 K)) ≤ P.1 at h
      rw [Ideal.one_eq_top] at h
      exact P.2.ne_top (top_unique h)
    change F 1 = he_sieve g S 1
    rw [he_sieve, if_pos hone]
    simpa only [F, if_pos rfl] using! h1.symm
  · have htop : I.1 ≠ ⊤ := by
      intro h
      apply hi
      apply Subtype.ext
      exact h.trans Ideal.one_eq_top.symm
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I.1 htop
    let Q : {P : Ideal (𝓞 K) // P.IsMaximal} := ⟨P, hP⟩
    filter_upwards [eventually_finset_mem_atTop Q] with S hS
    have hbad : ¬ ∀ R ∈ S, ¬ I.1 ≤ R.1 := fun h => h Q hS hle
    simp only [F, if_neg hi, he_sieve, if_neg hbad]

lemma hecke_euler (K : Type) [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    ∃ E : ℂ, HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => 1 - g P.1) E ∧
      (∑' I : (Ideal (𝓞 K))⁰, g I.1) * E = 1 := by
  let z := ∑' I : (Ideal (𝓞 K))⁰, g I.1
  let W := fun S : Finset {P : Ideal (𝓞 K) // P.IsMaximal} => ∏ P ∈ S, (1 - g P.1)
  have hprod (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) :
      (∑' I, he_sieve g S I) = z * W S := by
    induction S using Finset.induction_on with
    | empty => simp [he_sieve, z, W]
    | @insert P S hP ih =>
      rw [he_insert g hm hs S P hP, ih]
      unfold W
      rw [Finset.prod_insert hP]
      ring
  have hl : Tendsto (fun S => z * W S) atTop (𝓝 1) :=
    (he_limit g h1 hs).congr' (Eventually.of_forall hprod)
  have hz : z ≠ 0 := by
    intro h
    have hzero : Tendsto (fun S => z * W S) atTop (𝓝 0) := by
      simp only [h, zero_mul]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hzero hl)
  refine ⟨z⁻¹, ?_, mul_inv_cancel₀ hz⟩
  change Tendsto W atTop (𝓝 z⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] using hl.const_mul z⁻¹

theorem hecke_euler_product : EulerProduct := by
  intro K _ _
  refine ⟨hecke_sum K, ?_⟩
  intro χ hχ1 hm hb s hs
  let g (I : Ideal (𝓞 K)) := χ I * (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
  have h1 : g 1 = 1 := by
    simp only [g, hχ1, map_one, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, mul_one]
  have hg (I J : Ideal (𝓞 K)) : g (I*J) = g I * g J := by
    dsimp only [g]
    rw [hm, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Complex.ofReal_mul, mul_mul_mul_comm]
  have hsum : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1) := by
    refine Summable.of_norm_bounded (hecke_sum K s hs) ?_
    intro I
    dsimp only [g]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_of_le_one_left (by positivity) (hb _)
  exact hecke_euler K g h1 hg hsum

lemma wf_zeta (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    dedekindZeta K s * (∏' P : RP K, (1 - (((rn P : ℝ) ^ (-s) : ℝ) : ℂ))) = 1 := by
  let g (I : Ideal (𝓞 K)) := (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
  have h1 : g 1 = 1 := by simp [g]
  have hm (I J : Ideal (𝓞 K)) : g (I*J) = g I * g J := by
    simp only [g, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_mul]
  have hsum : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1) :=
    (Complex.ofRealCLM.hasSum (hecke_sum K s hs).hasSum).summable
  obtain ⟨E, hE, he⟩ := hecke_euler K g h1 hm hsum
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have hn : Function.support g ⊆ (↑(Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hi
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact hi (by simp [g, Real.zero_rpow (show -s ≠ 0 by linarith)])
  have hfull : HasSum g (∑' I : (Ideal (𝓞 K))⁰, g I.1) :=
    (hasSum_subtype_iff_of_support_subset hn).mp hsum.hasSum
  have hz : dedekindZeta K s = (∑' I : (Ideal (𝓞 K))⁰, g I.1) := by
    refine Eq.trans ?_ (hfull.tsum_fiberwise Ideal.absNorm).tsum_eq
    unfold dedekindZeta LSeries
    refine tsum_congr fun n => ?_
    let T := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
    let : Finite T := Ideal.finite_setOfPred_absNorm_eq n
    trans ∑' _I : T, (((n : ℝ)^(-s) : ℝ) : ℂ)
    · rw [LSeries.term_of_ne_zero' h0, tsum_const, nsmul_eq_mul, Complex.ofReal_cpow
        (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg, Complex.ofReal_natCast,
        div_eq_mul_inv]
    · refine tsum_congr fun I => ?_
      unfold g
      rw [I.2]
  rw [hz]
  change _ * (∏' P : RP K, (1 - g P.1)) = 1
  exact (congrArg ((∑' I : (Ideal (𝓞 K))⁰, g I.1) * ·) hE.tprod_eq).trans he

lemma ray_neg_log (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hn : ‖-z‖ < 1 := by
    rw [norm_neg]
    exact hz.trans_lt one_half_lt_one
  have hb := Complex.norm_log_one_add_sub_self_le hn
  rw [norm_neg] at hb
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (show 0 < 1 - ‖z‖ by linarith)]
    linarith
  have he : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by
    rw [sub_eq_add_neg (1 : ℂ) z]
    ring
  rw [he, norm_neg]
  calc
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
    _ ≤ ‖z‖ ^ 2 * 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
    _ = ‖z‖ ^ 2 := by ring
    _ ≤ 2 * ‖z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

lemma ray_log_cont (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ContinuousAt Complex.log (1 - z) := by
  apply continuousAt_clog
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg]
  exact hz.trans_lt one_half_lt_one

lemma wf_prime_log (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, (rn P : ℝ) ^ (-s)) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let ι := RP K
  let q : ι → ℕ := rn
  let χ : ι → ℂ := fun _ => 1
  have hχ (i : ι) : ‖χ i‖ ≤ 1 := (norm_one (α := ℂ)).le
  have hq (i : ι) : 2 ≤ q i := ray_norm_ge i
  have hs := ray_ps K
  let z : ι → ℝ → ℂ := fun i s => χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  let L : ι → ℝ → ℂ := fun i s => Complex.log (1-z i s)
  let R : ι → ℝ → ℂ := fun i s => -L i s - z i s
  have h2 (i : ι) : 2 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hp (i : ι) : 0 < (q i : ℝ) := lt_of_lt_of_le (by norm_num) (h2 i)
  have hz (i : ι) (s t : ℝ) (h : t ≤ s) : ‖z i s‖ ≤ (q i : ℝ) ^ (-t) := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _)]
    exact (mul_le_of_le_one_left (by positivity) (hχ i)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (h2 i)) (neg_le_neg h))
  have hhalf (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖z i s‖ ≤ 1/2 := by
    refine (hz i s 1 h).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) (h2 i)
  have hzc (i : ι) : Continuous (z i) := by
    dsimp [z]
    fun_prop (disch := exact (hp i).ne')
  have hLc (i : ι) : ContinuousOn (L i) (Set.Ici 1) := by
    intro s h
    exact ((ray_log_cont _ (hhalf i s h)).comp (f := fun t => 1 - z i t)
      (continuousAt_const.sub (hzc i).continuousAt)).continuousWithinAt
  have hRb (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖R i s‖ ≤ 2 * (q i : ℝ) ^ (-(2 : ℝ)) := by
    refine (ray_neg_log _ (hhalf i s h)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hz' := hz i s 1 h
    rw [Real.rpow_neg_one] at hz'
    rw [Real.rpow_neg (hp i).le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _
  have hRc : ContinuousOn (fun s => ∑' i, R i s) (Set.Ici 1) :=
    continuousOn_tsum (fun i => (hLc i).neg.sub (hzc i).continuousOn)
      ((hs 2 one_lt_two).mul_left 2) hRb
  have hsum (s : ℝ) (h : 1 < s) : Summable (fun i => z i s) :=
    .of_norm_bounded (hs s h) (fun i => hz i s s le_rfl)
  have hLs (s : ℝ) (h : 1 < s) : Summable (fun i => L i s) := by
    simpa only [L, sub_eq_add_neg] using
      Complex.summable_log_one_add_of_summable (hsum s h).neg
  have hrel (s : ℝ) (h : 1 < s) :
      (∑' i, L i s) = -(∑' i, R i s) - ∑' i, z i s := by
    dsimp only [R]
    rw [((hLs s h).neg).tsum_sub (hsum s h),tsum_neg]
    ring
  have hr : Tendsto (fun s => ∑' i, R i s) (𝓝[>] 1) (𝓝 (∑' i, R i 1)) :=
    (hRc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hlim := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.log
    (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)))
  refine ⟨_, (hlim.sub (Complex.continuous_re.continuousAt.tendsto.comp hr)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have ht : 1 < s := hs'
  have hexp : dedekindZeta K s * Complex.exp (∑' i, L i s) = 1 := by
    have he := Complex.cexp_tsum_eq_tprod (f := fun i => 1 - z i s)
      (fun i => sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact ne_of_gt ((hhalf i s ht.le).trans_lt one_half_lt_one)))) (hLs s ht)
    rw [show (∑' i, L i s) = ∑' i, Complex.log (1 - z i s) from rfl, he]
    simpa only [z, χ, q, one_mul] using wf_zeta K s ht
  have hx : dedekindZeta K s = (Complex.exp (∑' i, L i s))⁻¹ :=
    eq_inv_of_mul_eq_one_left hexp
  change Real.log ‖((s : ℂ) - 1) * dedekindZeta K s‖ - (∑' i, R i s).re = _
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr ht).le, hx, norm_inv, Complex.norm_exp,
    Real.log_mul (sub_pos.mpr ht).ne' (by positivity), Real.log_inv, Real.log_exp,
    hrel s ht, Complex.sub_re, Complex.neg_re, Complex.re_tsum (hsum s ht)]
  simp only [z, χ, q, one_mul, Complex.ofReal_re]
  ring

def wfTerm {K : Type} [Field K] [NumberField K] (d : ℕ) (s : ℝ) (P : RP K) : ℝ :=
  if (rn P).Prime ∧ ¬ rn P ∣ d then (rn P : ℝ)^(-s) else 0

lemma wf_sum (K : Type) [Field K] [NumberField K] (d : ℕ) (s : ℝ) (hs : 1 < s) :
    Summable (wfTerm (K := K) d s) := by
  apply (ray_ps K s hs).summable_of_eq_zero_or_self
  intro i
  unfold wfTerm
  split <;> simp

lemma wf_deg (K : Type) [Field K] [NumberField K] (d : ℕ) (hd : d ≠ 0) :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, wfTerm d s P) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let T (P : RP K) := (rn P).Prime ∧ ¬ rn P ∣ d
  let W (s : ℝ) (P : RP K) := if T P then 0 else (rn P : ℝ)^(-s)
  have hmaj : Summable (W 1) := by
    have hc (I : Ideal (𝓞 K)) : IsCoprime I (⊤ : Ideal (𝓞 K)) :=
      Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq I)
    simpa only [W, T, hc, and_true, Real.rpow_neg_one] using
      ray_exclusions K ⊤ top_ne_bot d hd
  have hpt (P : RP K) : Continuous (fun s => W s P) := by
    unfold W
    by_cases h : T P
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact continuous_const.rpow continuous_id.neg (fun _ => Or.inl
        (Nat.cast_ne_zero.mpr (ray_pos P).ne'))
  have hdom (P : RP K) (s : ℝ) (hs : s ∈ Set.Ici (1 : ℝ)) : ‖W s P‖ ≤ W 1 P := by
    unfold W
    split
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ray_pos P)
        (neg_le_neg (show 1 ≤ s from hs))
  have hcont : ContinuousOn (fun s => ∑' P, W s P) (Set.Ici 1) :=
    continuousOn_tsum (fun P => (hpt P).continuousOn) hmaj hdom
  obtain ⟨c, hc⟩ := wf_prime_log K
  have hlim : Tendsto (fun s => ∑' P, W s P) (𝓝[>] 1) (𝓝 (∑' P, W 1 P)) :=
    (hcont 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  refine ⟨_, (hc.sub hlim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (P : RP K) : wfTerm d s P = (rn P : ℝ)^(-s) - W s P := by
    unfold wfTerm W T
    split <;> simp
  have hw : Summable (W s) := .of_norm_bounded hmaj (fun P => hdom P s (show 1 ≤ s from le_of_lt hs))
  simp_rw [he, (ray_ps K s hs).tsum_sub hw]
  ring

/-! ## Real parts of sums over primes -/

def ubHecke : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)), f ≠ ⊥ → f ≠ ⊤ →
    ∀ χ : Ideal (𝓞 K) → ℂ, χ 1 = 1 →
      (∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J) →
      (∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0) →
      (∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), IsCoprime I f → χ I ^ n = 1) →
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        χ (Ideal.span {α}) = 1) →
      (∃ I : Ideal (𝓞 K), IsCoprime I f ∧ χ I ≠ 1) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℝ, 1 < s → ∃ E : ℂ,
        HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} =>
          1 - χ P.1 * (((Ideal.absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ)) E ∧ F s * E = 1

theorem ub_analytic (hreg : Regularised) (heuler : EulerProduct) : ubHecke := by
    intro K _ _ f hf0 hf χ h1 hm hz ho hp hnt
    obtain ⟨F,hF,hz1,he⟩ := hreg K f hf0 χ h1 hm hz ho hp (heuler K).1
    have hz' : F 1 = 0 := by
      obtain ⟨I,hI,hn⟩ := hnt
      apply hz1
      refine ⟨I,?_,hI,hn⟩
      intro hi
      apply hf
      simpa only [hi,Ideal.zero_eq_bot,bot_sup_eq] using hI.sup_eq
    have hd : Differentiable ℂ (dslope F 1) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hF.differentiableOn)
    have hbound (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
      obtain ⟨m,hm',he'⟩ := ho
      by_cases h : IsCoprime I f
      · exact (Complex.norm_eq_one_of_pow_eq_one (he' I h) hm'.ne').le
      · simp [hz I h]
    refine ⟨dslope F 1,hd,fun s hs => ?_⟩
    obtain ⟨E,hE,hFE⟩ := (heuler K).2 χ h1 hm hbound s hs
    have hs' : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
    have he' : ((s : ℂ) - 1) * dslope F 1 s = F s := by
      simpa only [smul_eq_mul,hz',sub_zero] using sub_smul_dslope F 1 (s : ℂ)
    refine ⟨E,hE,?_⟩
    apply mul_left_cancel₀ hs'
    rw [← mul_assoc,he',he s hs,mul_assoc,hFE]

lemma ray_unimod {G : Type} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (x : G) :
    ‖(χ x : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card G) ?_ Nat.card_pos.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]

set_option maxHeartbeats 1200000 in
lemma ub_log (K : Type) [Field K] [NumberField K] (χ : RP K → ℂ)
    (hχ : ∀ P, ‖χ P‖ ≤ 1) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hf : ∀ s : ℝ, 1 < s → ∃ E : ℂ,
      HasProd (fun P : RP K => 1 - χ P * (((rn P : ℝ)^(-s) : ℝ) : ℂ)) E ∧ F s * E = 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, (∑' P : RP K, (χ P).re * (rn P : ℝ)^(-s)) ≤ C := by
  let ι := RP K
  let q : ι → ℕ := rn
  have hq (i : ι) : 2 ≤ q i := ray_norm_ge i
  have hs := ray_ps K
  let z : ι → ℝ → ℂ := fun i s => χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  let L : ι → ℝ → ℂ := fun i s => Complex.log (1-z i s)
  let R : ι → ℝ → ℂ := fun i s => -L i s - z i s
  have h2 (i : ι) : 2 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hp (i : ι) : 0 < (q i : ℝ) := lt_of_lt_of_le (by norm_num) (h2 i)
  have hz (i : ι) (s t : ℝ) (h : t ≤ s) : ‖z i s‖ ≤ (q i : ℝ) ^ (-t) := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _)]
    exact (mul_le_of_le_one_left (by positivity) (hχ i)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (h2 i)) (neg_le_neg h))
  have hhalf (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖z i s‖ ≤ 1/2 := by
    refine (hz i s 1 h).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) (h2 i)
  have hzc (i : ι) : Continuous (z i) := by
    dsimp [z]
    fun_prop (disch := exact (hp i).ne')
  have hLc (i : ι) : ContinuousOn (L i) (Set.Ici 1) := by
    intro s h
    exact ((ray_log_cont _ (hhalf i s h)).comp (f := fun t => 1 - z i t)
      (continuousAt_const.sub (hzc i).continuousAt)).continuousWithinAt
  have hRb (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖R i s‖ ≤ 2 * (q i : ℝ) ^ (-(2 : ℝ)) := by
    refine (ray_neg_log _ (hhalf i s h)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hz' := hz i s 1 h
    rw [Real.rpow_neg_one] at hz'
    rw [Real.rpow_neg (hp i).le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _
  have hRc : ContinuousOn (fun s => ∑' i, R i s) (Set.Ici 1) :=
    continuousOn_tsum (fun i => (hLc i).neg.sub (hzc i).continuousOn)
      ((hs 2 one_lt_two).mul_left 2) hRb
  have hsum (s : ℝ) (h : 1 < s) : Summable (fun i => z i s) :=
    .of_norm_bounded (hs s h) (fun i => hz i s s le_rfl)
  have hLs (s : ℝ) (h : 1 < s) : Summable (fun i => L i s) := by
    simpa only [L, sub_eq_add_neg] using
      Complex.summable_log_one_add_of_summable (hsum s h).neg
  have hrel (s : ℝ) (h : 1 < s) :
      (∑' i, L i s) = -(∑' i, R i s) - ∑' i, z i s := by
    dsimp only [R]
    rw [((hLs s h).neg).tsum_sub (hsum s h),tsum_neg]
    ring
  have hr : Tendsto (fun s => ∑' i, R i s) (𝓝[>] 1) (𝓝 (∑' i, R i 1)) :=
    (hRc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hc : Tendsto (fun s : ℝ => ‖F (s : ℂ)‖) (𝓝[>] 1) (𝓝 ‖F 1‖) := by
    simpa only [Function.comp_apply, Complex.ofReal_one] using
      ((hF.continuous.comp Complex.continuous_ofReal).norm.continuousWithinAt
        (s := Set.Ioi 1) (x := 1)).tendsto
  let C := ‖F 1‖ + 1
  have hC : ‖F 1‖ < C := lt_add_one _
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hr
  refine ⟨Real.log C - ((∑' i, R i 1).re - 1), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds hC),
    hR.eventually (lt_mem_nhds (sub_one_lt _))] with s hs' hfs hrs
  have ht : 1 < s := hs'
  have hexp : F s * Complex.exp (∑' i, L i s) = 1 := by
    obtain ⟨E,he,he'⟩ := hf s ht
    have hh := Complex.cexp_tsum_eq_tprod (f := fun i => 1 - z i s)
      (fun i => sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact ne_of_gt ((hhalf i s ht.le).trans_lt one_half_lt_one)))) (hLs s ht)
    rw [show (∑' i, L i s) = ∑' i, Complex.log (1 - z i s) from rfl, hh]
    change F s * (∏' P : RP K, (1 - χ P * (((rn P : ℝ)^(-s) : ℝ) : ℂ))) = 1
    rw [he.tprod_eq]
    exact he'
  have hx : F s = (Complex.exp (∑' i, L i s))⁻¹ := eq_inv_of_mul_eq_one_left hexp
  have hfn : F s ≠ 0 := left_ne_zero_of_mul_eq_one hexp
  have hle := Real.log_le_log (norm_pos_iff.mpr hfn) (show ‖F s‖ ≤ C from le_of_lt hfs)
  rw [hx, norm_inv, Complex.norm_exp, Real.log_inv, Real.log_exp, hrel s ht,
    Complex.sub_re, Complex.neg_re, Complex.re_tsum (hsum s ht)] at hle
  simp only [z, q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hle
  change (∑' i, R i 1).re - 1 < (∑' i, R i s).re at hrs
  linarith

/-! ## Averaging over ray characters -/

lemma ub_orth (G : Type) [CommGroup G] [Finite G] [Fintype (G →* ℂˣ)] (x : G) :
    (∑ χ : G →* ℂˣ, (χ x : ℂ).re) = if x = 1 then (Nat.card G : ℝ) else 0 := by
  by_cases hx : x = 1
  · have hc : Fintype.card (G →* ℂˣ) = Nat.card G := by
      rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
    simp [hx, hc]
  · rw [if_neg hx]
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    have hne : (ψ x : ℂ) ≠ 1 := fun h => hψ (Units.ext h)
    let F : (G →* ℂˣ) → ℂ := fun χ => (χ x : ℂ)
    have hsum : ∑ χ, F χ = 0 := by
      refine eq_zero_of_mul_eq_self_left hne ?_
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) (fun χ => (ψ x : ℂ) * F χ) F (fun _ => rfl)
    exact (Complex.re_sum Finset.univ F).symm.trans (congrArg Complex.re hsum)

def ubTerm {K G : Type} [Field K] [NumberField K] [CommGroup G]
    (f : Ideal (𝓞 K)) (φ : Ideal (𝓞 K) → G) (s : ℝ) (P : RP K) : ℝ :=
  if IsCoprime P.val f ∧ φ P.val = 1 then (rn P : ℝ)^(-s) else 0

lemma ub_sum {K G : Type} [Field K] [NumberField K] [CommGroup G]
    (f : Ideal (𝓞 K)) (φ : Ideal (𝓞 K) → G) (s : ℝ) (hs : 1 < s) :
    Summable (ubTerm f φ s) := by
  apply (ray_ps K s hs).summable_of_eq_zero_or_self
  intro i
  unfold ubTerm
  split <;> simp

set_option maxHeartbeats 1800000 in
lemma ub_ray (hL : ubHecke) (K : Type) [Field K] [NumberField K]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤)
    (G : Type) [CommGroup G] [Finite G] (φ : Ideal (𝓞 K) → G)
    (hsur : ∀ x, ∃ J, IsCoprime J f ∧ φ J = x)
    (h1 : φ 1 = 1)
    (hmul : ∀ J J', IsCoprime J f → IsCoprime J' f → φ (J*J') = φ J * φ J')
    (hprin : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, (Nat.card G : ℝ) * (∑' P, ubTerm f φ s P) ≤
      (∑' P : RP K, (rn P : ℝ)^(-s)) + C := by
  letI : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let χ (c : G →* ℂˣ) (J : Ideal (𝓞 K)) : ℂ := if IsCoprime J f then (c (φ J) : ℂ) else 0
  let V (c : G →* ℂˣ) (s : ℝ) (P : RP K) := (χ c P.1).re * (rn P : ℝ)^(-s)
  let U (s : ℝ) (P : RP K) := (rn P : ℝ)^(-s)
  have hn (c : G →* ℂˣ) (J : Ideal (𝓞 K)) : ‖χ c J‖ ≤ 1 := by
    dsimp only [χ]
    split <;> simp [ray_unimod]
  have hspan (α : 𝓞 K) (hα : α - 1 ∈ f) : IsCoprime (Ideal.span {α}) f := by
    rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
    have hu : α ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have hv : α - 1 ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_right hα
    simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ f).sub_mem hu hv
  have hs (c : G →* ℂˣ) (s : ℝ) (ht : 1 < s) : Summable (V c s) := by
    refine Summable.of_norm_bounded (ray_ps K s ht) ?_
    intro P
    unfold V
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (rn P : ℝ)^(-s))]
    exact mul_le_of_le_one_left (by positivity) ((Complex.abs_re_le_norm _).trans (hn c P.1))
  have hc (c : G →* ℂˣ) :
      ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
        (∑' P, V c s P) ≤ (if c = 1 then (∑' P, U s P) else 0) + C := by
    by_cases hc' : c = 1
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s ht
      rw [if_pos hc', add_zero]
      refine (hs c s ht).tsum_le_tsum ?_ (ray_ps K s ht)
      intro P
      exact mul_le_of_le_one_left (by positivity)
        ((Complex.re_le_norm _).trans (hn c P.1))
    have hχ : χ c 1 = 1 := by simp only [χ,if_pos isCoprime_one_left,h1,map_one,Units.val_one]
    have hmul' (J J' : Ideal (𝓞 K)) : χ c (J*J') = χ c J * χ c J' := by
      by_cases h : IsCoprime J f
      · by_cases h' : IsCoprime J' f
        · simp [χ,h,h',h.mul_left h',hmul J J' h h']
        · simp [χ,IsCoprime.mul_left_iff,h']
      · simp [χ,IsCoprime.mul_left_iff,h]
    have hzero (J : Ideal (𝓞 K)) (h : ¬ IsCoprime J f) : χ c J = 0 := if_neg h
    have hpow (J : Ideal (𝓞 K)) (h : IsCoprime J f) : χ c J ^ Nat.card G = 1 := by
      dsimp only [χ]
      rw [if_pos h,← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    have hunit (α : 𝓞 K) (ha : α ≠ 0) (ha' : α - 1 ∈ f)
        (ht : ∀ τ : K →+* ℝ, 0 < τ (α : K)) : χ c (Ideal.span {α}) = 1 := by
      simp [χ,hspan α ha',hprin α ha ha' ht]
    have hnt : ∃ J : Ideal (𝓞 K), IsCoprime J f ∧ χ c J ≠ 1 := by
      by_contra! h
      apply hc'
      apply MonoidHom.ext
      intro x
      apply Units.ext
      obtain ⟨J,hJ,rfl⟩ := hsur x
      simpa only [χ,if_pos hJ, MonoidHom.one_apply, Units.val_one] using h J hJ
    obtain ⟨F,hF,he⟩ := hL K f hf0 hf (χ c) hχ hmul' hzero
      ⟨Nat.card G,Nat.card_pos,hpow⟩ hunit hnt
    simpa only [V, if_neg hc', zero_add] using
      ub_log K (fun P => χ c P.1) (fun P => hn c _) F hF he
  choose C hC using hc
  refine ⟨∑ c, C c, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hC] with s ht h
  have he (P : RP K) : (Nat.card G : ℝ) * ubTerm f φ s P = ∑ c : G →* ℂˣ, V c s P := by
    unfold V ubTerm χ
    by_cases hi : IsCoprime P.val f
    · simp only [hi, if_true, true_and, ← Finset.sum_mul, ub_orth G]
      split <;> simp
    · simp [hi]
  rw [← tsum_mul_left]
  simp_rw [he]
  rw [Summable.tsum_finsetSum (s := Finset.univ) (fun c _ => hs c s ht)]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, U] using
    (Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c))

/-! ## Comparison of the prime sums -/

private def wf_fiber_equiv {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    {P // π P = Q} ≃ Q.1.primesOver (𝓞 E) := by
  letI : Q.1.IsMaximal := Q.2
  exact
    { toFun := fun P => ⟨P.1.1, ⟨P.1.2.isPrime,
        ⟨(congrArg Subtype.val P.2.symm).trans (hπ P.1)⟩⟩⟩
      invFun := fun P => ⟨⟨P.1, Ideal.primesOver.isMaximal P⟩,
        Subtype.ext ((hπ ⟨P.1, Ideal.primesOver.isMaximal P⟩).trans P.2.2.over.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma wf_finite {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    Finite {P // π P = Q} := by
  letI : Q.1.IsMaximal := Q.2
  exact Finite.of_injective _ (wf_fiber_equiv π hπ Q).injective

lemma ub_count {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    (∑' P : {P // π P = Q}, ((P.1.1.ramificationIdx (𝓞 K) * P.1.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)) =
      (Module.finrank K E : ℝ) := by
  letI : Q.1.IsMaximal := Q.2
  let f := fun P : Q.1.primesOver (𝓞 E) =>
    ((P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
  calc
    _ = ∑' P, f P := (wf_fiber_equiv π hπ Q).tsum_eq f
    _ = (Module.finrank K E : ℝ) := by
      unfold f
      rw [tsum_fintype, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
        ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]

lemma ub_deg_one {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (P : RP E) (Q : RP K) (hQ : Q.1 = P.1.under (𝓞 K)) (hp : (rn P).Prime) :
    rn Q = rn P := by
  letI : P.1.IsMaximal := P.2
  letI : P.1.LiesOver Q.1 := ⟨hQ⟩
  exact (hp.pow_eq_iff.mp (Ideal.absNorm_pow_inertiaDeg Q.1 P.1)).1

set_option maxHeartbeats 1200000 in
lemma ub_compare (E K G : Type) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] [CommGroup G] (f : Ideal (𝓞 K)) (φ : Ideal (𝓞 K) → G)
    (d : ℕ) (h : ∀ P : RP E, (rn P).Prime → ¬ rn P ∣ d →
      IsCoprime (P.1.under (𝓞 K)) f ∧ φ (P.1.under (𝓞 K)) = 1)
    (s : ℝ) (hs : 1 < s) :
    (∑' P : RP E, wfTerm d s P) ≤
      (Module.finrank K E : ℝ) * (∑' Q, ubTerm f φ s Q) := by
  let π (P : RP E) : RP K := by
    letI : P.1.IsMaximal := P.2
    exact ⟨P.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  have hπ (P : RP E) : (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E)) := rfl
  have hS := (wf_sum E d s hs).hasSum.tsum_fiberwise π
  rw [← hS.tsum_eq, ← tsum_mul_left]
  refine hS.summable.tsum_le_tsum ?_ ((ub_sum f φ s hs).mul_left _)
  intro Q
  rw [← ub_count π hπ Q, ← tsum_mul_right]
  letI : Finite (π ⁻¹' {Q}) := wf_finite π hπ Q
  refine Summable.tsum_le_tsum ?_ Summable.of_finite Summable.of_finite
  intro P
  letI : P.val.1.IsMaximal := P.val.2
  have hQ : Q.val = P.val.1.under (𝓞 K) := congrArg Subtype.val P.property.symm
  have h1 : (1 : ℝ) ≤ ((P.val.1.ramificationIdx (𝓞 K) * P.val.1.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (P.val.1.ramificationIdx_pos _)
      (P.val.1.inertiaDeg_pos _))
  unfold wfTerm
  split
  · rename_i hp
    have ht : IsCoprime Q.val f ∧ φ Q.val = 1 := hQ.symm ▸ h P.1 hp.1 hp.2
    unfold ubTerm
    rw [if_pos ht, ub_deg_one P.val Q hQ hp.1]
    exact le_mul_of_one_le_left (by positivity) h1
  · unfold ubTerm
    split <;> positivity

/- The Weber bound uses only primes of absolute residue degree one
upstairs. The nonprincipal L-functions need only be bounded at one. -/
set_option maxHeartbeats 1400000 in
lemma ub_upper (hL : ubHecke) (E K G : Type) [Field E] [NumberField E] [Field K]
    [NumberField K] [Algebra K E] [CommGroup G] [Finite G]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) (φ : Ideal (𝓞 K) → G)
    (hsur : ∀ x, ∃ J, IsCoprime J f ∧ φ J = x)
    (h1 : φ 1 = 1)
    (hmul : ∀ J J', IsCoprime J f → IsCoprime J' f → φ (J*J') = φ J * φ J')
    (hprin : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1)
    (d : ℕ) (hd : d ≠ 0) (h : ∀ P : RP E, (rn P).Prime → ¬ rn P ∣ d →
      IsCoprime (P.1.under (𝓞 K)) f ∧ φ (P.1.under (𝓞 K)) = 1) :
    Nat.card G ≤ Module.finrank K E := by
  obtain ⟨a,ha⟩ := wf_deg E d hd
  obtain ⟨b,hb⟩ := wf_prime_log K
  obtain ⟨C,hC⟩ := ub_ray hL K f hf0 hf G φ hsur h1 hmul hprin
  let g : ℝ := Nat.card G
  let n : ℝ := Module.finrank K E
  by_contra! hg
  have hgn : 0 < g - n := sub_pos.mpr (by unfold g n; exact_mod_cast hg)
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using hi.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s ht
      exact sub_pos.mpr (show (1 : ℝ) < s from ht)
  have hneg : Tendsto (fun s : ℝ => (g-n) * Real.log (s - 1)) (𝓝[>] 1) atBot :=
    (tendsto_const_mul_atBot_of_pos hgn).mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have ht := (ha.const_mul g).sub ((hb.add_const C).const_mul n)
  refine not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' _ ?_ hneg) _ ht
  filter_upwards [self_mem_nhdsWithin,hC] with s hs hs'
  have hx := mul_le_mul_of_nonneg_left (ub_compare E K G f φ d h s hs)
    (show 0 ≤ g by unfold g; positivity)
  have hy := mul_le_mul_of_nonneg_left hs' (show 0 ≤ n by unfold n; positivity)
  unfold g n at *
  linarith only [hx,hy]

lemma ub_span_coprime {F : Type} [Field F] [NumberField F] (f : Ideal (𝓞 F))
    {α : 𝓞 F} (hα : α - 1 ∈ f) : IsCoprime (Ideal.span {α}) f := by
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
  have hu : α ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hv : α - 1 ∈ Ideal.span {α} ⊔ f := Ideal.mem_sup_right hα
  simpa only [sub_sub_cancel] using (Ideal.span {α} ⊔ f).sub_mem hu hv

set_option maxHeartbeats 1200000 in
lemma ub_image (hL : ubHecke) (E K G : Type) [Field E] [NumberField E] [Field K]
    [NumberField K] [Algebra K E] [CommGroup G] [Finite G]
    (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) (φ : Ideal (𝓞 K) → G)
    (h1 : φ 1 = 1)
    (hmul : ∀ J J', IsCoprime J f → IsCoprime J' f → φ (J*J') = φ J * φ J')
    (hprin : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1)
    (d : ℕ) (hd : d ≠ 0) (h : ∀ P : RP E, (rn P).Prime → ¬ rn P ∣ d →
      IsCoprime (P.1.under (𝓞 K)) f ∧ φ (P.1.under (𝓞 K)) = 1) :
    ∃ S : Subgroup G, Nat.card S ≤ Module.finrank K E ∧
      ∀ J, IsCoprime J f → φ J ∈ S := by
  let M : Submonoid G :=
    { carrier := {x | ∃ J, IsCoprime J f ∧ φ J = x}
      one_mem' := ⟨1, isCoprime_one_left, h1⟩
      mul_mem' := by
        rintro _ _ ⟨J,hJ,rfl⟩ ⟨I,hI,rfl⟩
        exact ⟨J*I,hJ.mul_left hI,hmul _ _ hJ hI⟩ }
  let S : Subgroup G :=
    { M with
      inv_mem' := by
        intro x hx
        have hv : x^(Nat.card G - 1) = x⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']
        rw [← hv]
        exact M.pow_mem hx _ }
  have he (J : Ideal (𝓞 K)) (hJ : IsCoprime J f) : φ J ∈ S := ⟨J,hJ,rfl⟩
  let ψ (J : Ideal (𝓞 K)) : S := if hh : IsCoprime J f then ⟨φ J,he J hh⟩ else 1
  have hp (J : Ideal (𝓞 K)) (hJ : IsCoprime J f) : (ψ J).1 = φ J := by
    simp only [ψ, dif_pos hJ]
  refine ⟨S,ub_upper hL E K S f hf0 hf ψ ?_ ?_ ?_ ?_ d hd ?_,he⟩
  · intro x
    obtain ⟨J,hJ,heq⟩ := x.2
    exact ⟨J,hJ,Subtype.ext ((hp J hJ).trans heq)⟩
  · exact Subtype.ext ((hp _ isCoprime_one_left).trans h1)
  · intro J I hj hi
    apply Subtype.ext
    rw [hp _ (hj.mul_left hi), Subgroup.coe_mul, hp _ hj, hp _ hi, hmul _ _ hj hi]
  · intro α ha hα ht
    exact Subtype.ext ((hp _ (ub_span_coprime f hα)).trans (hprin α ha hα ht))
  · intro P hp' hn
    obtain ⟨hi,heq⟩ := h P hp' hn
    exact ⟨hi, Subtype.ext ((hp _ hi).trans heq)⟩

/-! ## Norm congruences and total positivity -/

private lemma ub_norm_cong_aux {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (Ω : Type) [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (f : Ideal (𝓞 K)) (x : 𝓞 F)
    (hx : x - 1 ∈ f.map (algebraMap (𝓞 K) (𝓞 F))) :
    Algebra.intNorm (𝓞 K) (𝓞 F) x - 1 ∈ f := by
  let j : (F →ₐ[K] Ω) → (𝓞 F →ₐ[𝓞 K] 𝓞 Ω) := fun σ => RingOfIntegers.mapAlgHom σ
  have hp : algebraMap (𝓞 K) (𝓞 Ω) (Algebra.intNorm (𝓞 K) (𝓞 F) x) =
      ∏ σ : F →ₐ[K] Ω, j σ x := by
    apply RingOfIntegers.coe_injective (K := Ω)
    rw [map_prod]
    change algebraMap K Ω (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 F) x)) =
      ∏ σ : F →ₐ[K] Ω, σ (algebraMap (𝓞 F) F x)
    rw [Algebra.algebraMap_intNorm (L := F), Algebra.norm_eq_prod_embeddings K Ω]
  let g := f.map (algebraMap (𝓞 K) (𝓞 Ω))
  have hσ (σ : F →ₐ[K] Ω) : j σ x - 1 ∈ g := by
    have hle : f.map (algebraMap (𝓞 K) (𝓞 F)) ≤ g.comap (j σ).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change j σ (algebraMap (𝓞 K) (𝓞 F) r) ∈ g
      rw [(j σ).commutes]
      exact Ideal.mem_map_of_mem _ hr
    have h : j σ (x - 1) ∈ g := hle hx
    simpa only [map_sub, map_one] using h
  rw [← f.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 Ω), Ideal.mem_comap,
    map_sub, map_one, hp, ← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_prod]
  exact Finset.prod_eq_one fun σ _ => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (hσ σ)

lemma ub_norm_cong {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (f : Ideal (𝓞 K)) (x : 𝓞 F)
    (hx : x - 1 ∈ f.map (algebraMap (𝓞 K) (𝓞 F))) :
    Algebra.intNorm (𝓞 K) (𝓞 F) x - 1 ∈ f :=
  ub_norm_cong_aux (AlgebraicClosure K) f x hx

open scoped ComplexConjugate in
private lemma ub_field_norm_pos {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (x : F) (hx : x ≠ 0)
    (hp : ∀ τ : F →+* ℝ, 0 < τ x) (σ : K →+* ℝ) :
    0 < σ (Algebra.norm K x) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  have hσ (a : K) : algebraMap K ℂ a = (σ a : ℂ) := rfl
  let c (τ : F →ₐ[K] ℂ) : F →ₐ[K] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate τ.toRingHom
      commutes' := by
        intro a
        change conj (τ (algebraMap K F a)) = algebraMap K ℂ a
        rw [τ.commutes, hσ, Complex.conj_ofReal] }
  have hn (τ : F →ₐ[K] ℂ) : 0 < ‖τ x‖ :=
    norm_pos_iff.mpr ((map_ne_zero τ).mpr hx)
  have hs : (∏ τ : F →ₐ[K] ℂ, τ x / (‖τ x‖ : ℂ)) = 1 := by
    refine Finset.prod_ninvolution c ?_ ?_ (fun _ => Finset.mem_univ _) ?_
    · intro τ
      change τ x / (‖τ x‖ : ℂ) * (conj (τ x) / (‖conj (τ x)‖ : ℂ)) = 1
      rw [div_mul_div_comm, Complex.norm_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, ← sq]
      exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hn τ).ne'))
    · intro τ hne heq
      have hr : ComplexEmbedding.IsReal τ.toRingHom :=
        ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom heq)
      have hreal : (hr.embedding x : ℂ) = τ x := hr.coe_embedding_apply x
      apply hne
      rw [← hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp hr.embedding)]
      exact div_self (Complex.ofReal_ne_zero.mpr (hp hr.embedding).ne')
    · intro τ
      apply AlgHom.ext
      intro y
      change conj (conj (τ y)) = τ y
      simp
  have hprod : 0 < ∏ τ : F →ₐ[K] ℂ, ‖τ x‖ := Finset.prod_pos fun τ _ => hn τ
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod,
    div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hprod.ne'),
    ← Algebra.norm_eq_prod_embeddings K ℂ x, hσ] at hs
  rw [Complex.ofReal_injective hs]
  exact hprod

lemma ub_intNorm_pos {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (x : 𝓞 F) (hx : x ≠ 0) (hp : ∀ τ : F →+* ℝ, 0 < τ (x : F))
    (σ : K →+* ℝ) :
    0 < σ (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 F) x)) := by
  rw [Algebra.algebraMap_intNorm (L := F)]
  exact ub_field_norm_pos (x : F) (RingOfIntegers.coe_eq_zero_iff.not.mpr hx) hp σ

lemma ub_norm_abs {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0)
    (hp : ∀ τ : F →+* ℝ, 0 < τ (x : F)) :
    (Ideal.absNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
  have ht := ub_field_norm_pos (x : F) (RingOfIntegers.coe_eq_zero_iff.not.mpr hx) hp
    (algebraMap ℚ ℝ)
  rw [← Algebra.coe_norm_int, map_intCast] at ht
  have hi : 0 < Algebra.norm ℤ x := by exact_mod_cast ht
  rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs, abs_of_pos hi]

lemma ub_int_cong {F : Type} [Field F] [NumberField F] (m : ℕ) (x : 𝓞 F)
    (hx : x - 1 ∈ Ideal.span {(m : 𝓞 F)}) : (Algebra.norm ℤ x : ZMod m) = 1 := by
  let Ω := AlgebraicClosure ℚ
  let j : (F →ₐ[ℚ] Ω) → (𝓞 F →+* 𝓞 Ω) := fun σ => RingOfIntegers.mapRingHom σ.toRingHom
  have hp : algebraMap ℤ (𝓞 Ω) (Algebra.norm ℤ x) = ∏ σ : F →ₐ[ℚ] Ω, j σ x := by
    apply RingOfIntegers.coe_injective (K := Ω)
    rw [map_prod]
    change algebraMap ℚ Ω ((Algebra.norm ℤ x : ℤ) : ℚ) =
      ∏ σ : F →ₐ[ℚ] Ω, σ (algebraMap (𝓞 F) F x)
    rw [Algebra.coe_norm_int, Algebra.norm_eq_prod_embeddings ℚ Ω]
  let f : Ideal ℤ := Ideal.span {(m : ℤ)}
  have hσ (σ : F →ₐ[ℚ] Ω) : j σ x - 1 ∈ f.map (algebraMap ℤ (𝓞 Ω)) := by
    unfold f
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton]
    simpa only [map_natCast,map_sub,map_one] using
      map_dvd (j σ) (Ideal.mem_span_singleton.mp hx)
  have h : Algebra.norm ℤ x - 1 ∈ f := by
    rw [← f.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 Ω), Ideal.mem_comap,
      map_sub, map_one, hp, ← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_prod]
    exact Finset.prod_eq_one fun σ _ => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (hσ σ)
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd (Algebra.norm ℤ x - 1) m).mpr
    (Ideal.mem_span_singleton.mp h)
  rwa [Int.cast_sub,Int.cast_one,sub_eq_zero] at h'

lemma ub_witness {R : Type} [CommRing R] {I J : Ideal R} (h : IsCoprime I J) :
    ∃ x ∈ I, x - 1 ∈ J := by
  obtain ⟨x,hx,y,hy,he⟩ := Ideal.isCoprime_iff_exists.mp h
  exact ⟨x,hx,by rw [← he, sub_add_cancel_left]; exact J.neg_mem hy⟩

lemma ub_rel_coprime {F K : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {f : Ideal (𝓞 K)} {I : Ideal (𝓞 F)}
    (h : IsCoprime I (f.map (algebraMap (𝓞 K) (𝓞 F)))) :
    IsCoprime (Ideal.relNorm (𝓞 K) I) f := by
  obtain ⟨x,hx,he⟩ := ub_witness h
  have hn := ub_norm_cong f x he
  have hI : Ideal.relNorm (𝓞 K) (Ideal.span {x}) ≤ Ideal.relNorm (𝓞 K) I :=
    Ideal.relNorm_mono _ ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  rw [Ideal.relNorm_singleton] at hI
  apply Ideal.isCoprime_iff_sup_eq.mpr
  exact top_unique ((ub_span_coprime f hn).sup_eq.ge.trans (sup_le_sup_right hI f))

lemma ub_abs_unit {F : Type} [Field F] [NumberField F] (m : ℕ)
    (I : Ideal (𝓞 F)) (h : IsCoprime I (Ideal.span {(m : 𝓞 F)})) :
    IsUnit (Ideal.absNorm I : ZMod m) := by
  obtain ⟨x,hx,he⟩ := ub_witness h
  have hn := ub_int_cong m x he
  have hd : Ideal.absNorm I ∣ (Algebra.norm ℤ x).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact map_dvd _ (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  have hi : (Ideal.absNorm I : ℤ) ∣ Algebra.norm ℤ x := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have hj := map_dvd (Int.castRingHom (ZMod m)) hi
  simp only [Int.coe_castRingHom, Int.cast_natCast, hn] at hj
  exact isUnit_of_dvd_unit hj isUnit_one

def ubUnit (m n : ℕ) : (ZMod m)ˣ :=
  if h : IsUnit (n : ZMod m) then h.unit else 1

lemma ub_unit_val {m n : ℕ} (h : IsUnit (n : ZMod m)) :
    (ubUnit m n).val = (n : ZMod m) := by
  simp only [ubUnit,dif_pos h,IsUnit.unit_spec]

lemma ub_unit_eq {m n : ℕ} {u : (ZMod m)ˣ} (h : (n : ZMod m) = u.val) :
    ubUnit m n = u := by
  exact Units.ext ((ub_unit_val (show IsUnit (n : ZMod m) by rw [h]; exact u.isUnit)).trans h)

lemma ub_unit_mul {m n r : ℕ} (hn : IsUnit (n : ZMod m)) (hr : IsUnit (r : ZMod m)) :
    ubUnit m (n*r) = ubUnit m n * ubUnit m r := by
  apply ub_unit_eq
  rw [Units.val_mul, ub_unit_val hn, ub_unit_val hr, Nat.cast_mul]

/-! ## The induced map on ideals -/

def ubMod (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra K F] (f : Ideal (𝓞 K)) (m : ℕ) : Ideal (𝓞 F) :=
  f.map (algebraMap (𝓞 K) (𝓞 F)) * Ideal.span {(m : 𝓞 F)}

lemma ub_mod_nonzero {K : Type} [Field K] [NumberField K] (F : Type) [Field F]
    [NumberField F] [Algebra K F] {f : Ideal (𝓞 K)} (hf : f ≠ ⊥) {m : ℕ} (hm : 0 < m) :
    ubMod F f m ≠ ⊥ := by
  have ht : Ideal.span {(m : 𝓞 F)} ≠ ⊥ := fun h =>
    Nat.cast_ne_zero.mpr hm.ne' (Ideal.span_singleton_eq_bot.mp h)
  exact mul_ne_zero (Ideal.map_ne_bot_of_ne_bot hf) ht

lemma ub_mod_proper {K : Type} [Field K] [NumberField K] (F : Type) [Field F]
    [NumberField F] [Algebra K F] {f : Ideal (𝓞 K)} (hf : f ≠ ⊤) (m : ℕ) :
    ubMod F f m ≠ ⊤ := by
  intro h
  have ht := top_unique (h.ge.trans Ideal.mul_le_left)
  apply hf
  rw [← f.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 F), ht, Ideal.comap_top]

lemma ub_norm_one {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (R : RP F) (Q : RP K) (h : Q.1 = R.1.under (𝓞 K))
    (hn : rn R = rn Q) : Ideal.relNorm (𝓞 K) R.1 = Q.1 := by
  letI : Q.1.IsMaximal := Q.2
  letI : R.1.IsMaximal := R.2
  letI : R.1.LiesOver Q.1 := ⟨h⟩
  have hh : rn Q ^ R.1.inertiaDeg (𝓞 K) = rn R := Ideal.absNorm_pow_inertiaDeg _ _
  rw [hn] at hh
  have he : R.1.inertiaDeg (𝓞 K) = 1 :=
    Nat.pow_right_injective (ray_norm_ge Q) (hh.trans (pow_one (rn Q)).symm)
  rw [Ideal.relNorm_eq_pow_of_isMaximal R.1 Q.1,he,pow_one]

lemma ub_mod_good {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (m : ℕ) (R : RP F) (Q : RP K) (h : Q.1 = R.1.under (𝓞 K))
    (hn : rn R = rn Q) {f : Ideal (𝓞 K)} (hQ : IsCoprime Q.1 f)
    (hu : IsUnit (rn Q : ZMod m)) : IsCoprime R.1 (ubMod F f m) := by
  apply IsCoprime.mul_right_iff.mpr
  constructor
  · let i := algebraMap (𝓞 K) (𝓞 F)
    have hc : IsCoprime (Q.1.map i) (f.map i) := by
      rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup, hQ.sup_eq, Ideal.map_top]
    apply hc.of_isCoprime_of_dvd_left
    exact Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr h.le)
  · have hv : (rn R).Coprime m := hn.symm ▸ (ZMod.isUnit_iff_coprime _ _).mp hu
    have hw : IsCoprime (rn R : 𝓞 F) (m : 𝓞 F) := by
      simpa only [map_natCast] using hv.isCoprime.map (algebraMap ℤ (𝓞 F))
    exact ((Ideal.isCoprime_span_singleton_iff _ _).mpr hw).of_isCoprime_of_dvd_left
      (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr R.1.absNorm_mem))

/- Push ideals down by the relative norm and record the absolute
norm modulo m. The product modulus controls both components. -/
set_option maxHeartbeats 2100000 in
lemma ub_pair (hL : ubHecke) (E F K G : Type) [Field E] [NumberField E]
    [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [CommGroup G] [Finite G] (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤)
    (φ : Ideal (𝓞 K) → G) (h1 : φ 1 = 1)
    (hmul : ∀ J J', IsCoprime J f → IsCoprime J' f → φ (J*J') = φ J * φ J')
    (hprin : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1)
    (m : ℕ) [NeZero m] (d : ℕ) (hd : d ≠ 0)
    (hsplit : ∀ T : RP E, (rn T).Prime → ¬ rn T ∣ d →
      IsCoprime (T.1.under (𝓞 K)) f ∧ φ (T.1.under (𝓞 K)) = 1 ∧ (rn T : ZMod m) = 1) :
    ∃ S : Subgroup (G × (ZMod m)ˣ), Nat.card S ≤ Module.finrank F E ∧
      ∀ (Q : RP K) (R : RP F), Q.1 = R.1.under (𝓞 K) → rn R = rn Q →
      IsCoprime Q.1 f → ∀ b : (ZMod m)ˣ, (rn Q : ZMod m) = b.val → (φ Q.1,b) ∈ S := by
  let u := ubMod F f m
  let N : Ideal (𝓞 F) →*₀ Ideal (𝓞 K) := Ideal.relNorm (𝓞 K)
  let ψ (I : Ideal (𝓞 F)) := (φ (N I), ubUnit m (Ideal.absNorm I))
  have hu (I : Ideal (𝓞 F)) (hI : IsCoprime I u) :
      IsCoprime (N I) f ∧ IsUnit (Ideal.absNorm I : ZMod m) :=
    ⟨ub_rel_coprime (IsCoprime.mul_right_iff.mp hI).1,
      ub_abs_unit m I (IsCoprime.mul_right_iff.mp hI).2⟩
  have hone : ψ 1 = 1 := by
    apply Prod.ext
    · change φ (N 1) = 1
      rw [map_one,h1]
    · change ubUnit m (Ideal.absNorm (1 : Ideal (𝓞 F))) = 1
      apply ub_unit_eq
      simp
  have hm (I J : Ideal (𝓞 F)) (hI : IsCoprime I u) (hJ : IsCoprime J u) :
      ψ (I*J) = ψ I * ψ J := by
    unfold ψ
    rw [map_mul N, hmul _ _ (hu I hI).1 (hu J hJ).1, map_mul Ideal.absNorm,
      ub_unit_mul (hu I hI).2 (hu J hJ).2]
    rfl
  have hp (x : 𝓞 F) (hx : x ≠ 0) (he : x - 1 ∈ u)
      (ht : ∀ τ : F →+* ℝ, 0 < τ (x : F)) : ψ (Ideal.span {x}) = 1 := by
    have hnf := ub_norm_cong f x (Ideal.mul_le_left he)
    have hnm := ub_int_cong m x (Ideal.mul_le_right he)
    have hne : Algebra.intNorm (𝓞 K) (𝓞 F) x ≠ 0 := by
      intro heq
      apply hf
      rw [Ideal.eq_top_iff_one]
      simpa only [heq, zero_sub, neg_neg] using f.neg_mem hnf
    apply Prod.ext
    · change φ (Ideal.relNorm (𝓞 K) (Ideal.span {x})) = 1
      rw [Ideal.relNorm_singleton]
      exact hprin _ hne hnf (ub_intNorm_pos x hx ht)
    · change ubUnit m (Ideal.absNorm (Ideal.span {x})) = 1
      apply ub_unit_eq
      rw [← ub_norm_abs x hx ht, Int.cast_natCast] at hnm
      exact hnm
  have hgood (Q : RP K) (R : RP F) (hi : Q.1 = R.1.under (𝓞 K))
      (hn : rn R = rn Q) (hc : IsCoprime Q.1 f) (b : (ZMod m)ˣ)
      (hb : (rn Q : ZMod m) = b.val) :
      IsCoprime R.1 u ∧ ψ R.1 = (φ Q.1,b) := by
    refine ⟨ub_mod_good m R Q hi hn hc (by rw [hb]; exact b.isUnit), ?_⟩
    change (φ (Ideal.relNorm (𝓞 K) R.1),ubUnit m (rn R)) = _
    rw [ub_norm_one R Q hi hn,hn,ub_unit_eq hb]
  have hT (T : RP E) (ht : (rn T).Prime) (hn : ¬ rn T ∣ d) :
      IsCoprime (T.1.under (𝓞 F)) u ∧ ψ (T.1.under (𝓞 F)) = 1 := by
    letI : T.1.IsMaximal := T.2
    let Q : RP K := ⟨T.1.under (𝓞 K),Ideal.IsMaximal.under _ _⟩
    let R : RP F := ⟨T.1.under (𝓞 F),Ideal.IsMaximal.under _ _⟩
    have hQ := ub_deg_one T Q rfl ht
    have hR := ub_deg_one T R rfl ht
    obtain ⟨hc,hφ,hb⟩ := hsplit T ht hn
    have hφ' : φ Q.1 = 1 := hφ
    have h' := hgood Q R (Ideal.under_under T.1).symm (hR.trans hQ.symm)
      hc 1 (by rw [hQ]; exact hb)
    rw [hφ'] at h'
    exact h'
  obtain ⟨S,hS,h⟩ := ub_image hL E F _ u (ub_mod_nonzero F hf0 (NeZero.pos m))
    (ub_mod_proper F hf m) ψ hone hm hp d hd hT
  refine ⟨S,hS,?_⟩
  intro Q R hi hn hc b hb
  obtain ⟨hr,he⟩ := hgood Q R hi hn hc b hb
  exact he ▸ h R.1 hr

/-! ## Fourier inversion on a cyclotomic generator -/

lemma ub_trace (G : Type) [Group G] [Fintype G] {R : Type} [CommRing R] [IsDomain R]
    [MulSemiringAction G R] (m : ℕ) (z : R) (hz : z ^ m = 1)
    (h : ∀ g : G, g • z = z → g = 1) (y : R) :
    ∑ j ∈ Finset.range m, z ^ (m - j) * (∑ g : G, g • (y * z ^ j)) = (m : R) * y := by
  simp only [Finset.mul_sum, smul_mul', smul_pow']
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _)]
  · calc
      _ = ∑ _j ∈ Finset.range m, y := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [one_smul]
        rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hj).le, hz, mul_one]
      _ = (m : R) * y := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro g _ hg
    have hne : g • z ≠ z := fun he => hg (h g he)
    have hp := geom_sum₂_mul (g • z) z m
    rw [← smul_pow' g z m, hz, smul_one, sub_self] at hp
    have hu := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hne)
    calc
      _ = ((g • y) * z) * (∑ j ∈ Finset.range m, (g • z) ^ j * z ^ (m - 1 - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm := Finset.mem_range.mp hj
        rw [show m - j = m - 1 - j + 1 by omega, pow_succ]
        ring
      _ = 0 := by rw [hu, mul_zero]

lemma ub_fourier (G : Type) [Group G] [Fintype G] {R : Type} [CommRing R] [IsDomain R]
    [MulSemiringAction G R] {D : Type} [CommRing D] [IsDomain D]
    (m : ℕ) (z : R) (hz : z ^ m = 1) (h : ∀ g : G, g • z = z → g = 1)
    (f l : R →+* D) (hm : (m : D) ≠ 0)
    (he : ∀ x : R, (∀ g : G, g • x = x) → f x = l x) (ht : f z = l z) :
    ∀ x : R, f x = l x := by
  have hs (x : R) : f (∑ g : G, g • x) = l (∑ g : G, g • x) := by
    apply he
    intro a
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => (mul_smul a g x).symm
  intro x
  apply mul_left_cancel₀ hm
  rw [← map_natCast f, ← map_mul, ← ub_trace G m z hz h x, map_sum]
  conv_rhs => rw [map_natCast f, ← map_natCast l, ← map_mul, ← ub_trace G m z hz h x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, ht, hs]

lemma ub_res_pow {K : Type} [Field K] [NumberField K] (P : RP K) (x : 𝓞 K) :
    x - x ^ rn P ∈ P.1 := by
  letI : P.1.IsMaximal := P.2
  letI := Ideal.Quotient.field P.1
  letI := Fintype.ofFinite (𝓞 K ⧸ P.1)
  have hc : rn P = Fintype.card (𝓞 K ⧸ P.1) := by
    change Nat.card (𝓞 K ⧸ P.1) = _
    rw [Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq,map_pow,hc,FiniteField.pow_card]

lemma ub_degree {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (Q : RP K) (R : RP F) (h : Q.1 = R.1.under (𝓞 K))
    (ha : ∀ x : 𝓞 F, x - x ^ rn Q ∈ R.1) : rn R = rn Q := by
  letI : R.1.IsMaximal := R.2
  letI : R.1.LiesOver Q.1 := ⟨h⟩
  let D := 𝓞 F ⧸ R.1
  letI : Field D := Ideal.Quotient.field R.1
  have ht : ∀ y : D, y ^ rn Q = y := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := Ideal.Quotient.eq.mpr (ha x)
    rw [map_pow] at hx
    exact hx.symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Dˣ)
  have hg' : g ^ rn Q = g := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht _)
  have hv : g^(rn Q - 1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ,Nat.sub_add_cancel (ray_pos Q),hg',one_mul]
  have hd := orderOf_dvd_of_pow_eq_one hv
  rw [hg,Nat.card_units] at hd
  have ht' := Nat.le_of_dvd (Nat.sub_pos_of_lt (ray_norm_ge Q)) hd
  change rn R - 1 ≤ rn Q - 1 at ht'
  have he : rn Q ^ R.1.inertiaDeg (𝓞 K) = rn R := Ideal.absNorm_pow_inertiaDeg _ _
  have hl := Nat.le_self_pow (R.1.inertiaDeg_pos (𝓞 K)).ne' (rn Q)
  have := ray_norm_ge Q
  omega

lemma ub_qpower {E K : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (Q : RP K) (T : RP E) (h : Q.1 = T.1.under (𝓞 K)) :
    ∃ l : 𝓞 E →+* 𝓞 E ⧸ T.1, ∀ y : 𝓞 E, l y = Ideal.Quotient.mk T.1 (y ^ rn Q) := by
  letI : Q.1.IsMaximal := Q.2
  letI : T.1.IsMaximal := T.2
  letI : T.1.LiesOver Q.1 := ⟨h⟩
  letI := Ideal.Quotient.field Q.1
  letI := Ideal.Quotient.field T.1
  letI := Fintype.ofFinite (𝓞 K ⧸ Q.1)
  obtain ⟨p,hp,n,hn,he⟩ := FiniteField.card' (𝓞 K ⧸ Q.1)
  have hc := CharP.of_ringHom_of_ne_zero
    (algebraMap (𝓞 K ⧸ Q.1) (𝓞 E ⧸ T.1)) p hn.ne_zero
  haveI : ExpChar (𝓞 E ⧸ T.1) p := .prime hn
  have hq : rn Q = p ^ (n : ℕ) := by
    change Nat.card (𝓞 K ⧸ Q.1) = _
    rw [Nat.card_eq_fintype_card, he]
  refine ⟨(iterateFrobenius _ p n).comp (Ideal.Quotient.mk T.1), fun y => ?_⟩
  rw [RingHom.comp_apply,iterateFrobenius_def,hq,map_pow]

set_option maxHeartbeats 1200000 in
lemma ub_transfer {E L K : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L E] [IsGalois L E] [Algebra K E]
    (Q : RP K) (T : RP E) (hQ : Q.1 = T.1.under (𝓞 K)) (m : ℕ)
    (hc : (rn Q).Coprime m) (z : 𝓞 E) (hz : z ^ m = 1)
    (hs : ∀ g : E ≃ₐ[L] E, g • z = z → g = 1)
    (τ : E ≃ₐ[ℚ] E) (ht : τ • z = z ^ rn Q)
    (h : ∀ y : 𝓞 L, let x := algebraMap (𝓞 L) (𝓞 E) y
        τ • x - x ^ rn Q ∈ T.1) :
    ∀ x : 𝓞 E, τ • x - x ^ rn Q ∈ T.1 := by
  letI : T.1.IsMaximal := T.2
  let D := 𝓞 E ⧸ T.1
  let f : 𝓞 E →+* D := (Ideal.Quotient.mk T.1).comp
    (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom
  have hf (y : 𝓞 E) : f y = Ideal.Quotient.mk T.1 (τ • y) := rfl
  obtain ⟨l,hl⟩ := ub_qpower Q T hQ
  have hm : (m : D) ≠ 0 := by
    have hq : (rn Q : D) = 0 := by
      have hh : (rn Q : 𝓞 K) ∈ Q.1 := Q.1.absNorm_mem
      rw [hQ,Ideal.under_def,Ideal.mem_comap,map_natCast] at hh
      simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hh
    have hi : IsCoprime (rn Q : D) (m : D) := by
      simpa only [map_natCast] using hc.isCoprime.map (algebraMap ℤ D)
    rw [hq] at hi
    exact (isCoprime_zero_left.mp hi).ne_zero
  have he (x : 𝓞 E) (hx : ∀ g : E ≃ₐ[L] E, g • x = x) : f x = l x := by
    obtain ⟨y,rfl⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 L) x hx
    rw [hf,hl,Ideal.Quotient.eq]
    exact h y
  have ht' : f z = l z := by rw [hf, hl, ht]
  intro x
  rw [← Ideal.Quotient.eq, ← hf, ← hl]
  exact ub_fourier (E ≃ₐ[L] E) m z hz hs f l hm he ht' x

/-! ## Lifting the Frobenius congruence -/

set_option maxHeartbeats 1600000 in
lemma ub_lift {K F L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra K F] [Algebra F E] [Algebra K L] [Algebra L E] [Algebra K E]
    [IsScalarTower K F E] [IsScalarTower K L E] [IsGalois L E]
    (Q : RP K) (P : RP L) (hP : Q.1 = P.1.under (𝓞 K)) (m : ℕ)
    (hc : (rn Q).Coprime m) (z : 𝓞 E) (hz : z ^ m = 1)
    (hs : ∀ g : E ≃ₐ[L] E, g • z = z → g = 1)
    (τ : E ≃ₐ[ℚ] E) (ht : τ • z = z ^ rn Q)
    (hfix : ∀ x : F, τ (algebraMap F E x) = algebraMap F E x)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ x : L, τ (algebraMap L E x) = algebraMap L E (g x))
    (h : ∀ y : 𝓞 L, g • y - y ^ rn Q ∈ P.1) :
    ∃ R : RP F, Q.1 = R.1.under (𝓞 K) ∧ rn R = rn Q := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨U,hu,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) P.1
    ((RingOfIntegers.ker_algebraMap_eq_bot L E).le.trans bot_le)
  let T : RP E := ⟨U,hu⟩
  let R : RP F := ⟨U.under (𝓞 F),Ideal.IsMaximal.under _ _⟩
  have hT : Q.1 = T.1.under (𝓞 K) := by
    have he' : U.under (𝓞 L) = P.1 := he
    rw [hP, ← he', Ideal.under_under]
  have hR : Q.1 = R.1.under (𝓞 K) :=
    hT.trans (Ideal.under_under (B := 𝓞 F) T.1).symm
  have hτ : ∀ x : 𝓞 E, τ • x - x ^ rn Q ∈ T.1 := by
    apply ub_transfer Q T hT m hc z hz hs τ ht
    intro y
    let i := algebraMap (𝓞 L) (𝓞 E)
    have hi : τ • i y = i (g • y) := RingOfIntegers.ext (hg (y : L))
    have hy := h y
    rw [← he, Ideal.mem_comap, map_sub, map_pow] at hy
    change τ • i y - i y ^ rn Q ∈ U
    rwa [hi]
  refine ⟨R,hR,ub_degree Q R hR ?_⟩
  intro x
  let j := algebraMap (𝓞 F) (𝓞 E)
  have hj : τ • j x = j x := RingOfIntegers.ext (hfix (x : F))
  change j (x - x ^ rn Q) ∈ T.1
  rw [map_sub,map_pow]
  simpa only [hj] using hτ (j x)

lemma wf_char {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) :
    Nat.card (ℤ ⧸ P.1.under ℤ) = p := by
  have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
  rw [← hI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma wf_pow_restrict {E L : Type} [Field E] [Field L] [CharZero L] [CharZero E] (i : L →ₐ[ℚ] E)
    (σ : E ≃ₐ[ℚ] E) (g : L ≃ₐ[ℚ] L) (h : ∀ x, σ (i x) = i (g x)) (k : ℕ) :
    ∀ x, (σ^k) (i x) = i ((g^k) x) := by
  intro x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h]

lemma wf_pow_root {E : Type} [Field E] [NumberField E] (P : RP E)
    (p m : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ m)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    {z : E} (hz : z^m = 1) (hn : 0 < m) : τ z = z ^ p := by
  let φ := (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom.toIntAlgHom
  have hφ : φ.IsArithFrobAt P.1 := by
    intro x
    rw [wf_char P p hp hm]
    exact hτ x
  let y : 𝓞 E := ⟨z,IsIntegral.of_pow (R := ℤ) hn (hz ▸ isIntegral_one)⟩
  have hy : y ^ m = 1 := Subtype.ext hz
  have hm' : (m : 𝓞 E) ∉ P.1 := by
    intro h
    have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
    have h' : (m : ℤ) ∈ P.1.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact h
    rw [← hI.over, Ideal.mem_span_singleton] at h'
    exact hd (by exact_mod_cast h')
  have h := hφ.apply_of_pow_eq_one hy hm'
  rw [wf_char P p hp hm] at h
  exact congrArg (fun u : 𝓞 E => (u : E)) h

lemma ub_split_root {E : Type} [Field E] [NumberField E] (m : ℕ) [NeZero m]
    (z : E) (hz : IsPrimitiveRoot z m) (T : RP E) (hp : (rn T).Prime)
    (hd : ¬ rn T ∣ m) : (rn T : ZMod m) = 1 := by
  have h := wf_pow_root T (rn T) m hp T.1.absNorm_mem hd 1
    (fun x => by simpa only [one_smul] using ub_res_pow T x) hz.pow_eq_one (NeZero.pos m)
  have ht : z ^ rn T = z ^ 1 := h.symm.trans (pow_one z).symm
  have hv := (hz.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.mp ht
  rw [← hz.eq_orderOf] at hv
  exact ((ZMod.natCast_eq_natCast_iff _ _ m).mpr hv).trans Nat.cast_one

set_option maxHeartbeats 1200000 in
lemma ub_split {E K L G : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [CommGroup G] (f : Ideal (𝓞 K)) (φ : Ideal (𝓞 K) → G)
    (hs : ∀ Q, IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
      P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
      ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q ∈ P) → φ Q = 1)
    (m : ℕ) [NeZero m] (z : E) (hz : IsPrimitiveRoot z m)
    (T : RP E) (hp : (rn T).Prime) (hd : ¬ rn T ∣ m * Ideal.absNorm f) :
    IsCoprime (T.1.under (𝓞 K)) f ∧ φ (T.1.under (𝓞 K)) = 1 ∧ (rn T : ZMod m) = 1 := by
  letI : T.1.IsMaximal := T.2
  let P : RP L := ⟨T.1.under (𝓞 L), Ideal.IsMaximal.under _ _⟩
  let Q : RP K := ⟨T.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  have hn : rn Q = rn T := ub_deg_one T Q rfl hp
  have hc : IsCoprime Q.1 f := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra he
    have hl : f ≤ Q.1 := (le_sup_right : f ≤ Q.1 ⊔ f).trans (Q.2.eq_of_le he le_sup_left).ge
    apply hd
    rw [← hn]
    exact dvd_mul_of_dvd_right (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hl)) _
  refine ⟨hc, hs _ hc ⟨P.1,P.2,Ideal.under_under T.1,?_⟩,
    ub_split_root m z hz T hp (fun hv => hd (dvd_mul_of_dvd_left hv _))⟩
  intro x
  change x - x ^ rn Q ∈ P.1
  rw [hn, ← ub_deg_one T P rfl hp]
  exact ub_res_pow P x

/-! ## The cyclic fixed field -/

set_option maxHeartbeats 2600000 in
lemma ub_cyclic (hL : ubHecke) (E L K G : Type) [Field E] [NumberField E]
    [Field L] [NumberField L] [Field K] [NumberField K] [Algebra K L] [Algebra L E]
    [IsGalois L E] [CommGroup G] [Finite G] (f : Ideal (𝓞 K)) (hf0 : f ≠ ⊥) (hf : f ≠ ⊤)
    (φ : Ideal (𝓞 K) → G) (h1 : φ 1 = 1)
    (hmul : ∀ J J', IsCoprime J f → IsCoprime J' f → φ (J*J') = φ J * φ J')
    (hprin : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1)
    (hs : ∀ Q, IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
      P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
      ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q ∈ P) → φ Q = 1)
    (m : ℕ) [NeZero m] (g : L ≃ₐ[ℚ] L) (a : (ZMod m)ˣ)
    (hg : ∀ x : K, g (algebraMap K L x) = algebraMap K L x)
    (δ : E ≃ₐ[ℚ] E) (hd : orderOf δ = orderOf a)
    (he : ∀ x : L, δ (algebraMap L E x) = algebraMap L E (g x))
    (z : E) (hz : IsPrimitiveRoot z m)
    (hstab : ∀ u : E ≃ₐ[L] E, u z = z → u = 1)
    (ha : ∀ k : ℕ, (δ ^ k) z = z ^ (a ^ k).val.val) :
    ∃ S : Subgroup (G × (ZMod m)ˣ), Nat.card S ≤ orderOf a ∧
      ∀ (Q : Ideal (𝓞 K)) (k : ℕ), IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, (g^k) • x - x ^ Ideal.absNorm Q ∈ P) →
        (Ideal.absNorm Q : ZMod m) = (a^k).val → (φ Q, a^k) ∈ S := by
  letI : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  let H := Subgroup.zpowers δ
  let F := IntermediateField.fixedField H
  have hK (x : K) : algebraMap K E x ∈ F := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro u hu
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, δ ^ k = u := mem_powers_iff_mem_zpowers.mpr hu
    clear hu
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,IsScalarTower.algebraMap_apply K L E, he,hg]
  letI : Algebra K F := ((algebraMap K E).codRestrict F hK).toAlgebra
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  have hv : Ideal.absNorm f ≠ 0 := fun h => hf0 (Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨S,hS,h⟩ := ub_pair hL E F K G f hf0 hf φ h1 hmul hprin m
    (m * Ideal.absNorm f) (mul_ne_zero (NeZero.ne _) hv) (ub_split f φ hs m z hz)
  have hdeg : Module.finrank F E = orderOf a :=
    (IntermediateField.finrank_fixedField_eq_card H).trans ((Nat.card_zpowers δ).trans hd)
  refine ⟨S,hS.trans_eq hdeg,?_⟩
  rintro Q k hq ⟨P,hp,rfl,hp'⟩ hb
  let U : RP L := ⟨P,hp⟩
  let V : RP K := ⟨P.under (𝓞 K),Ideal.IsMaximal.under _ _⟩
  have hV : (rn V : ZMod m) = (a ^ k).val := hb
  have hc : (rn V).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [hV]; exact (a^k).isUnit)
  let y : 𝓞 E := ⟨z,hz.isIntegral (NeZero.pos m)⟩
  have hy : y^m = 1 := RingOfIntegers.ext hz.pow_eq_one
  have ht : (δ^k) • y = y^rn V := by
    apply RingOfIntegers.ext
    change (δ^k) z = z^rn V
    rw [ha, (hz.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← hz.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hV]
  have hfix (x : F) : (δ^k) (algebraMap F E x) = algebraMap F E x :=
    (IntermediateField.mem_fixedField_iff H _).mp x.2 _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) k)
  have hi := wf_pow_restrict (IsScalarTower.toAlgHom ℚ L E) δ g he k
  obtain ⟨W, hw, hn⟩ := ub_lift V U rfl m hc y hy
    (fun u hu => hstab u (congrArg (fun t : 𝓞 E => (t : E)) hu))
    (δ ^ k) ht hfix (g ^ k) hi hp'
  exact h V W hw hn hq (a^k) hV

/-! ## Construction of the compositum -/

lemma wf_disjoint (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → m.Coprime M →
      ∃ B : IntermediateField ℚ ℂ, IsCyclotomicExtension {m} ℚ B ∧ A.LinearDisjoint B := by
  have hcyc (n : ℕ) : ∃ B : IntermediateField ℚ ℂ, IsCyclotomicExtension {n} ℚ B := by
    exact ⟨_, IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {n} ℚ ℂ (fun k _ hk => ⟨_, Complex.isPrimitiveRoot_exp k hk⟩)⟩
  let D : Set ℕ := {d | ∃ n : ℕ, 0 < n ∧ ∃ B : IntermediateField ℚ ℂ,
    IsCyclotomicExtension {n} ℚ B ∧ Module.finrank ℚ ↥(A ⊓ B) = d}
  have hne : D.Nonempty := by
    obtain ⟨B, hB⟩ := hcyc 1
    exact ⟨_, 1, Nat.one_pos, B, hB, rfl⟩
  have hbd : BddAbove D := by
    refine ⟨Module.finrank ℚ A, ?_⟩
    rintro d ⟨n, _, B, _, rfl⟩
    exact IntermediateField.finrank_le_of_le_right (show A ⊓ B ≤ A from inf_le_left)
  obtain ⟨M, hM, C, hC, hmax⟩ := Nat.sSup_mem hne hbd
  refine ⟨M, hM, ?_⟩
  intro m hm hcop
  obtain ⟨B, hB⟩ := hcyc m
  refine ⟨B, hB, ?_⟩
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (m * M) := ⟨(Nat.mul_pos hm hM).ne'⟩
  letI : IsCyclotomicExtension {M} ℚ C := hC
  letI : IsCyclotomicExtension {m} ℚ B := hB
  letI : FiniteDimensional ℚ C := IsCyclotomicExtension.finite_of_singleton M ℚ C
  letI : FiniteDimensional ℚ B := IsCyclotomicExtension.finite_of_singleton m ℚ B
  have hGal : IsGalois ℚ B := IsCyclotomicExtension.isGalois {m} ℚ B
  have hsup : IsCyclotomicExtension {m * M} ℚ ↥(B ⊔ C) := by
    rw [← hcop.lcm_eq_mul]
    exact @IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ _ _ _ m M B C hB hC _ _
  have hBC : B.LinearDisjoint C := by
    letI : IsCyclotomicExtension {m * M} ℚ ↥(B ⊔ C) := hsup
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [IsCyclotomicExtension.Rat.finrank (m * M) ↥(B ⊔ C),
      IsCyclotomicExtension.Rat.finrank m B, IsCyclotomicExtension.Rat.finrank M C,
      Nat.totient_mul hcop]
  have heq : A ⊓ C = A ⊓ (B ⊔ C) := by
    have hle : A ⊓ (B ⊔ C) ≤ A := inf_le_left
    letI : FiniteDimensional ℚ ↥(A ⊓ (B ⊔ C)) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion_injective hle)
    apply IntermediateField.eq_of_le_of_finrank_le (inf_le_inf_left A le_sup_right)
    rw [hmax]
    exact le_csSup hbd ⟨m * M, Nat.mul_pos hm hM, B ⊔ C, hsup, rfl⟩
  have hsub : B ⊓ A ≤ A ⊓ C := by
    rw [heq]
    exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  have hBA : B ⊓ A = ⊥ := by
    apply le_bot_iff.mp
    exact (show B ⊓ A ≤ B ⊓ C from le_inf inf_le_left (hsub.trans inf_le_right)).trans
      hBC.inf_eq_bot.le
  apply IntermediateField.LinearDisjoint.symm
  exact @IntermediateField.LinearDisjoint.of_inf_eq_bot ℚ ℂ _ _ _ B A hGal _ _ hBA

open scoped TensorProduct in
set_option maxHeartbeats 800000 in
lemma wf_tensor (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (hd : A.LinearDisjoint B) (g : A ≃ₐ[ℚ] A) (h : B ≃ₐ[ℚ] B)
    (ho : orderOf g ∣ orderOf h) :
    ∃ δ : (↥(A ⊔ B) ≃ₐ[ℚ] ↥(A ⊔ B)), orderOf δ = orderOf h ∧
      (∀ x : A, δ (IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left) x) =
        IntermediateField.inclusion le_sup_left (g x)) ∧
      (∀ y : B, δ (IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right) y) =
        IntermediateField.inclusion le_sup_right (h y)) := by
  let i := IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right)
  -- Multiplication identifies the tensor product with the compositum.
  let e : (A ⊗[ℚ] B) ≃ₐ[ℚ] ↥(A ⊔ B) :=
    (Subalgebra.LinearDisjoint.mulMap (IntermediateField.linearDisjoint_iff'.mp hd)).trans
      (Subalgebra.equivOfEq _ _ (IntermediateField.sup_toSubalgebra_of_left A B).symm)
  have ei (x : A) : e (x ⊗ₜ[ℚ] (1 : B)) = i x := by
    apply Subtype.ext
    exact mul_one (x : ℂ)
  have ej (y : B) : e ((1 : A) ⊗ₜ[ℚ] y) = j y := by
    apply Subtype.ext
    exact one_mul (y : ℂ)
  let T : ((A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) →* ((A ⊗[ℚ] B) ≃ₐ[ℚ] (A ⊗[ℚ] B)) :=
    { toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
      map_one' := Algebra.TensorProduct.congr_refl
      map_mul' := fun p q => Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2 }
  let D := e.autCongr.toMonoidHom.comp T
  have di (p : (A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) (x : A) : D p (i x) = i (p.1 x) := by
    rw [← ei, ← ei]
    change e (Algebra.TensorProduct.congr p.1 p.2 (e.symm (e (x ⊗ₜ[ℚ] (1 : B))))) = _
    rw [e.symm_apply_apply]
    change e ((p.1 x) ⊗ₜ[ℚ] (p.2 1)) = _
    rw [map_one]
  have dj (p : (A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) (y : B) : D p (j y) = j (p.2 y) := by
    rw [← ej, ← ej]
    change e (Algebra.TensorProduct.congr p.1 p.2 (e.symm (e ((1 : A) ⊗ₜ[ℚ] y)))) = _
    rw [e.symm_apply_apply]
    change e ((p.1 1) ⊗ₜ[ℚ] (p.2 y)) = _
    rw [map_one]
  have hinj : Function.Injective D := by
    intro p q hpq
    apply Prod.ext
    · apply AlgEquiv.ext
      intro x
      apply i.injective
      change i (p.1 x) = i (q.1 x)
      rw [← di p, ← di q, hpq]
    · apply AlgEquiv.ext
      intro y
      apply j.injective
      change j (p.2 y) = j (q.2 y)
      rw [← dj p, ← dj q, hpq]
  refine ⟨D (g, h), ?_, di (g, h), dj (g, h)⟩
  rw [orderOf_injective D hinj, Prod.orderOf_mk, Nat.lcm_eq_right_iff_dvd]
  exact ho

open IntermediateField in
lemma ub_stab (A B : IntermediateField ℚ ℂ) [NumberField A] [NumberField B]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ B]
    (g : ↥(A ⊔ B) ≃ₐ[ℚ] ↥(A ⊔ B))
    (ha : ∀ x : A, g (inclusion (show A ≤ A ⊔ B from le_sup_left) x) =
      inclusion le_sup_left x)
    (hz : g (inclusion (show B ≤ A ⊔ B from le_sup_right)
      (IsCyclotomicExtension.zeta m ℚ B)) =
        inclusion le_sup_right (IsCyclotomicExtension.zeta m ℚ B)) :
    g = 1 := by
  let i := inclusion (show A ≤ A ⊔ B from le_sup_left)
  let j := inclusion (show B ≤ A ⊔ B from le_sup_right)
  have hb : g.toAlgHom.comp j = j := by
    apply ((IsCyclotomicExtension.zeta_spec m ℚ B).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    exact hz
  let A' : IntermediateField ℚ ↥(A ⊔ B) := A.restrict le_sup_left
  let B' : IntermediateField ℚ ↥(A ⊔ B) := B.restrict le_sup_right
  have htop : A' ⊔ B' = ⊤ := by
    apply (lift_inj (E := A' ⊔ B') (E' := ⊤)).mp
    rw [IntermediateField.lift_top, IntermediateField.lift_sup]
    rw [lift_restrict le_sup_left, lift_restrict le_sup_right]
  rw [← Subgroup.mem_bot, ← IntermediateField.fixingSubgroup_top, ← htop,
    IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  constructor
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨a, rfl⟩ : ∃ a : A, i a = x := hx
    exact ha a
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨b, rfl⟩ : ∃ b : B, j b = y := hy
    exact DFunLike.congr_fun hb b

set_option maxHeartbeats 3000000 in
theorem ub_done (hL : ubHecke) : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro L _ _ σ C K f G _ _ φ hf0 hf hφ
  obtain ⟨h1,hmul,hprin,hs⟩ := hφ
  let A : IntermediateField ℚ ℂ := L.toIntermediateField (fun q => SubfieldClass.ratCast_mem L q)
  letI : NumberField A := inferInstanceAs (NumberField L)
  letI : IsGalois ℚ A := inferInstanceAs (IsGalois ℚ L)
  obtain ⟨M,hM,h⟩ := wf_disjoint A
  refine ⟨M,hM,?_⟩
  intro m hm hc g a ho
  obtain ⟨B,hB,hd⟩ := h m hm hc
  letI : NeZero m := ⟨hm.ne'⟩
  letI : IsCyclotomicExtension {m} ℚ B := hB
  letI : NumberField B := { to_charZero := inferInstance,
                             to_finiteDimensional := IsCyclotomicExtension.finite_of_singleton m ℚ B }
  let e := IsCyclotomicExtension.Rat.galEquivZMod m B
  let b := e.symm a
  have hb : orderOf b = orderOf a := e.symm.orderOf_eq a
  have hog : orderOf g.val ∣ orderOf b := by rwa [Subgroup.orderOf_coe,hb]
  obtain ⟨δ,hδ,hg,hb'⟩ := wf_tensor A B hd g.val b hog
  let E := A ⊔ B
  letI : NumberField E := { to_charZero := inferInstance,
                             to_finiteDimensional := IntermediateField.finiteDimensional_sup A B }
  have hBG : IsGalois ℚ B := IsCyclotomicExtension.isGalois {m} ℚ B
  letI : Normal ℚ E := @IntermediateField.normal_sup ℚ ℂ _ _ _ A B
    (inferInstance : IsGalois ℚ A).to_normal hBG.to_normal
  letI : IsGalois ℚ E := IsGalois.mk
  let i := IntermediateField.inclusion (show A ≤ E from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ E from le_sup_right)
  letI : Algebra L E := (show L →+* E from i.toRingHom).toAlgebra
  letI : IsGalois L E := IsGalois.tower_top_of_isGalois ℚ L E
  let ζ := IsCyclotomicExtension.zeta m ℚ B
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ B
  have hz' : IsPrimitiveRoot (j ζ) m := hz.map_of_injective (f := j) j.injective
  have hfix (x : K) : g.1 (algebraMap K L x) = algebraMap K L x :=
    (IntermediateField.mem_fixedField_iff C _).mp x.2 _ g.property
  have hstab (u : E ≃ₐ[L] E) (hu : u (j ζ) = j ζ) : u = 1 := by
    have ht := ub_stab A B m (u.restrictScalars ℚ) (fun x => u.commutes x) hu
    exact AlgEquiv.ext fun x => DFunLike.congr_fun ht x
  have ha (k : ℕ) : (δ ^ k) (j ζ) = (j ζ) ^ (a ^ k).val.val := by
    refine (wf_pow_restrict j δ b hb' k ζ).trans ?_
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      m B (b^k) hz.pow_eq_one]
    change j (ζ ^ (e (b^k)).val.val) = _
    rw [map_pow e, show e b = a from e.apply_symm_apply a, map_pow j]
  exact ub_cyclic hL E L K G f hf0 hf φ h1 hmul hprin hs m g.1 a hfix δ (hδ.trans hb)
    hg (j ζ) hz' hstab ha

end

end WeberIndex

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  WeberIndex.ub_done (WeberIndex.ub_analytic WeberIndex.Smoothing.ms_continuation
    WeberIndex.hecke_euler_product)
