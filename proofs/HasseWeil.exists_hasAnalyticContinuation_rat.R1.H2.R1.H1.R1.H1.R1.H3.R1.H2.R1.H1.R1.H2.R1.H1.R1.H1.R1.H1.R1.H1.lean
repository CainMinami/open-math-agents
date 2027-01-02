import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Cyclic reciprocity and the two signs of a quadratic field

First prove the cyclic reciprocity law for a relative Galois extension
of number fields. We require a principal generator to be positive only
at the real places that ramify. This distinction will let us determine
the signs one at a time.

The upper bound for the index comes from averaging Hecke characters on
norms of ideals. The needed boundedness at one follows from smoothing
the ideal series on a lattice. A separate argument with Dedekind zeta
functions produces weak Frobenius witnesses. Comparing two cyclotomic
moduli specifies a power of a single class for each prime.

For the lower bound, count ambiguous ideal classes using the unit lattice
and the norm on signs. An integral lattice obtained from a relative normal
basis gives the congruence form of Hilbert's theorem 90. Comparing indices
now identifies the cyclic quotient.

For a character, pass to the fixed field of its kernel. To isolate a real
sign, twist by the action on a square root of minus one. The twist removes
ramification at the specified real place and changes the prime values by
the character modulo four. The norm of a principal ideal detects whether
the signs differ. Finally use approximation to treat two negative signs.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee260937544494b59ac3a6410de74ab3fa83463a/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee903fbf729bc80ac872b00bdf8f64e31f4da856/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9353bdb7d2a9777c27c47989ae58812993966724/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean

namespace QuadraticReciprocityLaw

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

/-! ## Finite differences of lattice sums -/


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

/-! ## Degree-one primes and Frobenius -/

private def wf_cut {G : Type} [Group G] (H : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) : Prop :=
  u ∈ H ∧ ∀ J ∈ S, u ∉ J

private lemma wf_cut_insert {G : Type} [Group G] (H J : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) (w : ℝ) :
    (if wf_cut H (insert J S) u then w else 0) =
      (if wf_cut H S u then w else 0) - (if wf_cut (H ⊓ J) S u then w else 0) := by
  have h1 : wf_cut H (insert J S) u ↔ wf_cut H S u ∧ u ∉ J := by
    simp only [wf_cut, Finset.forall_mem_insert]
    tauto
  have h2 : wf_cut (H ⊓ J) S u ↔ wf_cut H S u ∧ u ∈ J := by
    simp only [wf_cut, Subgroup.mem_inf]
    tauto
  by_cases h : wf_cut H S u <;> by_cases j : u ∈ J <;> simp [h1, h2, h, j]

private lemma wf_cut_limit {X G : Type} [Group G] [Fintype G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (S : Finset (Subgroup G)) (H : Subgroup G) :
    ∃ c : ℝ, Tendsto (fun s : ℝ =>
      (∑' x, if wf_cut H S (τ x) then W s x else 0) +
      (∑ u : G, if wf_cut H S u then (1 : ℝ) else 0) * Real.log (s - 1))
      (𝓝[>] 1) (𝓝 c) := by
  have hsum (A : Subgroup G) (U : Finset (Subgroup G)) (s : ℝ) (ht : 1 < s) :
      Summable (fun x => if wf_cut A U (τ x) then W s x else 0) := by
    apply (hs s ht).summable_of_eq_zero_or_self
    intro x
    split <;> simp
  induction S using Finset.induction_on generalizing H with
  | empty =>
    have hc : (∑ u : G, if u ∈ H then (1 : ℝ) else 0) = (Nat.card H : ℝ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card]
      exact congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_subtype (fun u : G => u ∈ H)).symm
    have hcut (u : G) (w : ℝ) :
        (if wf_cut H ∅ u then w else 0) = (if u ∈ H then w else 0) := by
      simp [wf_cut]
    simpa only [hcut, hc] using hh H
  | @insert J S _ ih =>
    obtain ⟨a, ha⟩ := ih H
    obtain ⟨b, hb⟩ := ih (H ⊓ J)
    refine ⟨a - b, (ha.sub hb).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [wf_cut_insert H J S, Finset.sum_sub_distrib,
      (hsum H S s ht).tsum_sub (hsum (H ⊓ J) S s ht)]
    ring

lemma wf_generator {X G : Type} [Group G] [Finite G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (g : G) : ∃ x : X, Subgroup.zpowers (τ x) = Subgroup.zpowers g ∧
      ∃ s : ℝ, 1 < s ∧ W s x ≠ 0 := by
  letI := Fintype.ofFinite G
  let H := Subgroup.zpowers g
  let S := (Finset.univ.image (fun u : G => Subgroup.zpowers u)).filter (fun J => J < H)
  have hg : wf_cut H S g := by
    refine ⟨Subgroup.mem_zpowers _, ?_⟩
    intro J hJ hgJ
    exact (Finset.mem_filter.mp hJ).2.not_ge (Subgroup.zpowers_le.mpr hgJ)
  let d := ∑ u : G, if wf_cut H S u then (1 : ℝ) else 0
  have hd : 0 < d := by
    unfold d
    refine Finset.sum_pos' (fun _ _ => by split <;> simp) ?_
    exact ⟨g, Finset.mem_univ _, by rw [if_pos hg]; exact zero_lt_one⟩
  by_contra hn
  have hz (s : ℝ) (ht : 1 < s) (x : X) : (if wf_cut H S (τ x) then W s x else 0) = 0 := by
    split
    · rename_i hx
      by_contra hne
      refine hn ⟨x, ?_, s, ht, hne⟩
      have hle : Subgroup.zpowers (τ x) ≤ H := Subgroup.zpowers_le.mpr hx.1
      by_contra he
      have hmem : Subgroup.zpowers (τ x) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (τ x)), lt_of_le_of_ne hle he⟩
      exact hx.2 _ hmem (Subgroup.mem_zpowers _)
    · rfl
  obtain ⟨c, hc⟩ := wf_cut_limit τ W hs hh S H
  have hfin : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [hz s ht, tsum_zero, zero_add, d]
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using hi.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s ht
      exact sub_pos.mpr (show (1 : ℝ) < s from ht)
  have hneg : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) atBot :=
    (tendsto_const_mul_atBot_of_pos hd).mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)
  exact not_tendsto_nhds_of_tendsto_atBot hneg c hfin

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

lemma wf_count {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (e : RP E → ℕ) (Q : RP K)
    (h : ∀ P : RP E, π P = Q →
      P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e P) :
    (∑' P : {P // π P = Q}, (e P.val : ℝ)) = (Module.finrank K E : ℝ) := by
  letI : Q.1.IsMaximal := Q.2
  let f := fun P : Q.1.primesOver (𝓞 E) =>
    ((P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
  calc
    _ = ∑' P : {P // π P = Q}, f (wf_fiber_equiv π hπ Q P) := by
      refine tsum_congr fun P => ?_
      change (e P.1 : ℝ) =
        ((P.1.1.ramificationIdx (𝓞 K) * P.1.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
      rw [(h P.1 P.2).1, (h P.1 P.2).2, one_mul]
    _ = ∑' P, f P := (wf_fiber_equiv π hπ Q).tsum_eq f
    _ = (Module.finrank K E : ℝ) := by
      unfold f
      rw [tsum_fintype, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
        ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]


lemma wf_small {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : ∀ x : 𝓞 K, x - x ^ p ∈ Q.1) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (𝓞 K ⧸ Q.1) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hbot : ∀ y : 𝓞 K ⧸ Q.1, y ∈ (⊥ : Subfield (𝓞 K ⧸ Q.1)) := by
    intro y
    apply (Subfield.mem_bot_iff_pow_eq_self (𝓞 K ⧸ Q.1) p).mpr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := Ideal.Quotient.eq.mpr (h x)
    rw [map_pow] at hx
    exact hx.symm
  calc
    rn Q = Nat.card (𝓞 K ⧸ Q.1) := rfl
    _ = Nat.card (⊥ : Subfield (𝓞 K ⧸ Q.1)) :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv hbot)).symm
    _ = p := Subfield.card_bot (𝓞 K ⧸ Q.1) p

lemma wf_prime_eq {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : (rn Q).Prime) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  have hp0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr Q.1.absNorm_mem
  rw [map_natCast] at hp0 hq0
  exact (CharP.ringChar_of_prime_eq_zero h hq0).symm.trans
    (CharP.ringChar_of_prime_eq_zero hp hp0)

lemma wf_unram_abs {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs) :
    letI : P.1.IsPrime := P.2.isPrime
    Algebra.IsUnramifiedAt ℤ P.1 := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd' : ¬ (p : ℤ) ∣ NumberField.discr E := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hp').mp hd' P.1 P.2.isPrime
    (by simpa only [Int.cast_natCast] using hm)

lemma wf_unram {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (P : RP E) (Q : RP K)
    (hQ : Q.1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (p e : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (hq : rn Q = p) (he : rn P = p^e) :
    P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e := by
  letI : P.1.IsMaximal := P.2
  letI : P.1.LiesOver Q.1 := ⟨hQ⟩
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  letI : Algebra.IsUnramifiedAt (𝓞 K) P.1 :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ P.1
  refine ⟨Ideal.ramificationIdx_eq_one P.1 (𝓞 K), ?_⟩
  have hn : rn Q ^ P.1.inertiaDeg (𝓞 K) = rn P := Ideal.absNorm_pow_inertiaDeg Q.1 P.1
  rw [hq, he] at hn
  exact Nat.pow_right_injective hp.two_le hn

lemma wf_char {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) :
    Nat.card (ℤ ⧸ P.1.under ℤ) = p := by
  have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
  rw [← hI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma wf_choose (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (P : RP E) :
    ∃ (p e : ℕ) (τ : E ≃ₐ[ℚ] E), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧
    rn P = p ^ e ∧ ∀ x : 𝓞 E, τ • x - x ^ p ∈ P.1 := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p,e,_,hm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (E ≃ₐ[ℚ] E) P.1
  refine ⟨p,e,τ,hp,hm,hn,fun x => ?_⟩
  have h : τ • x - x ^ Nat.card (ℤ ⧸ P.1.under ℤ) ∈ P.1 := hτ x
  rwa [wf_char P p hp hm] at h

set_option maxHeartbeats 1000000 in
private lemma wf_relative {L : Type} [Field L] [NumberField L]
    (C : Subgroup (L ≃ₐ[ℚ] L)) (P : RP L) :
    ∃ a : C, ∀ x : 𝓞 L, a • x -
      x ^ Ideal.absNorm (P.1.under (𝓞 (IntermediateField.fixedField C))) ∈ P.1 := by
  let K := IntermediateField.fixedField C
  let ι := algebraMap (𝓞 K) (𝓞 L)
  have fixed (x : 𝓞 K) (a : C) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (IntermediateField.mem_fixedField_iff _ _).mp (x : K).property a.1 a.2
  letI : SMulCommClass C (𝓞 K) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 K) (𝓞 L) C := by
    constructor
    intro y hy
    have hyK : (y : L) ∈ K := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g,hg⟩)
    let x : K := ⟨(y : L),hyK⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : P.1.IsMaximal := P.2
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) C P.1
  exact ⟨a,fun x => ha x⟩

lemma wf_unique {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (σ τ : E ≃ₐ[ℚ] E) (hσ : ∀ x : 𝓞 E, σ • x - x^p ∈ P.1)
    (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) : σ = τ := by
  letI : P.1.IsMaximal := P.2
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  let F (g : E ≃ₐ[ℚ] E) := (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toIntAlgHom
  have H (g : E ≃ₐ[ℚ] E) (h : ∀ x : 𝓞 E, g • x - x^p ∈ P.1) :
      (F g).IsArithFrobAt P.1 := by
    intro x
    rw [wf_char P p hp hm]
    exact h x
  have he := (H σ hσ).eq_of_isUnramifiedAt (H τ hτ) P.1.primeCompl_le_nonZeroDivisors
  have hr : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 E)
    intro x
    exact congrArg (fun φ : (𝓞 E) →ₐ[ℤ] (𝓞 E) => (φ x : E)) he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hr x

lemma wf_below {E : Type} [Field E] [NumberField E] (H : Subgroup (E ≃ₐ[ℚ] E))
    (P : RP E) (Q : RP (IntermediateField.fixedField H))
    (hQ : Q.1 = P.1.under (𝓞 (IntermediateField.fixedField H))) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) :
    τ ∈ H ↔ rn Q = p := by
  let K := IntermediateField.fixedField H
  let i := algebraMap (𝓞 K) (𝓞 E)
  constructor
  · intro h
    refine wf_small Q p hp ?_ ?_
    · rw [hQ, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hm
    · intro x
      have hf : τ • i x = i x := by
        exact RingOfIntegers.ext ((IntermediateField.mem_fixedField_iff _ _).mp
          (x : K).property τ h)
      rw [hQ, Ideal.under_def, Ideal.mem_comap, map_sub, map_pow]
      simpa only [hf] using hτ (i x)
  · intro h
    obtain ⟨a, ha⟩ := wf_relative H P
    have hv : Ideal.absNorm (P.1.under (𝓞 K)) = p := by rw [← hQ]; exact h
    rw [hv] at ha
    exact (wf_unique P p hp hm hd τ a.val hτ ha).symm ▸ a.property

def wfWeight {E : Type} [Field E] [NumberField E] (d : ℕ) (p e : RP E → ℕ)
    (s : ℝ) (P : RP E) : ℝ :=
  if p P ∣ d then 0 else (e P : ℝ) * (p P : ℝ) ^ (-s)

set_option maxHeartbeats 1500000 in
lemma wf_fibres {E : Type} [Field E] [NumberField E] (d : ℕ)
    (hd : (NumberField.discr E).natAbs ∣ d)
    (p e : RP E → ℕ) (τ : RP E → (E ≃ₐ[ℚ] E))
    (h : ∀ P, (p P).Prime ∧ (p P : 𝓞 E) ∈ P.1 ∧ rn P = p P ^ e P ∧
      ∀ x : 𝓞 E, τ P • x - x ^ p P ∈ P.1)
    (H : Subgroup (E ≃ₐ[ℚ] E)) (s : ℝ) (hs : 1 < s) :
    Summable (fun P => if τ P ∈ H then wfWeight d p e s P else 0) ∧
    (∑' P, if τ P ∈ H then wfWeight d p e s P else 0) =
      (Nat.card H : ℝ) * ∑' Q : RP (IntermediateField.fixedField H), wfTerm d s Q := by
  let K := IntermediateField.fixedField H
  let π (P : RP E) : RP K := by
    haveI : P.1.IsMaximal := P.2
    exact ⟨P.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  have hπ (P : RP E) : (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E)) := rfl
  let F (P : RP E) := if τ P ∈ H then wfWeight d p e s P else 0
  have fib (Q : RP K) :
      (∑' P : {P // π P = Q}, F P.val) = (Nat.card H : ℝ) * wfTerm d s Q := by
    have hQ (P : RP E) (hP : π P = Q) : Q.1 = P.1.under (𝓞 K) :=
      congrArg Subtype.val hP.symm
    have hmem (P : RP E) (hP : π P = Q) : (p P : 𝓞 K) ∈ Q.1 := by
      rw [hQ P hP, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact (h P).2.1
    have hiff (P : RP E) (hP : π P = Q) (hpd : ¬ p P ∣ d) :
        τ P ∈ H ↔ rn Q = p P :=
      wf_below H P Q (hQ P hP) (p P) (h P).1 (h P).2.1
        (fun h' => hpd (dvd_trans h' hd)) (τ P) (h P).2.2.2
    unfold wfTerm
    split
    · rename_i hq
      have he (P : RP E) (hP : π P = Q) : rn Q = p P :=
        wf_prime_eq Q _ (h P).1 (hmem P hP) hq.1
      have hn (P : RP E) (hP : π P = Q) : ¬ p P ∣ d := (he P hP) ▸ hq.2
      have hc := wf_count π hπ e Q (fun P hP => wf_unram P Q (hQ P hP) _ _
        (h P).1 (h P).2.1 (fun h' => hn P hP (dvd_trans h' hd)) (he P hP) (h P).2.2.1)
      rw [← IntermediateField.finrank_fixedField_eq_card H, ← hc, ← tsum_mul_right]
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      rw [if_pos ((hiff P.1 P.2 (hn _ P.2)).mpr (he _ P.2)), if_neg (hn _ P.2), he _ P.2]
    · rename_i hq
      rw [mul_zero]
      trans (∑' _P : {P // π P = Q}, (0 : ℝ))
      swap
      · simp
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      split
      · rename_i hτ
        split
        · rfl
        · rename_i hn
          exact (hq (by rw [(hiff P.1 P.2 hn).mp hτ]; exact ⟨(h P.1).1,hn⟩)).elim
      · rfl
  have hf : Summable F := by
    refine (summable_partition (f := F) (s := fun Q : RP K => {P | π P = Q})
      (fun P => ?_) (fun P => ⟨π P,rfl,fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · unfold F wfWeight
      split_ifs <;> positivity
    · intro Q
      letI : Finite {P : RP E | π P = Q} := wf_finite π hπ Q
      exact Summable.of_finite
    · exact ((wf_sum K d s hs).mul_left (Nat.card H : ℝ)).congr fun Q => (fib Q).symm
  refine ⟨hf, ?_⟩
  rw [← (hf.hasSum.tsum_fiberwise π).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fib

/-! ## A weak Frobenius theorem -/

/- Weak Frobenius for a cyclic subgroup. The exclusions include the
discriminant, so every surviving Frobenius lift is unique at its prime. -/
set_option maxHeartbeats 1200000 in
lemma wf_weak (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (g : E ≃ₐ[ℚ] E) (m : ℕ) (hm : m ≠ 0) :
    ∃ (P : RP E) (p k : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧ ¬ p ∣ m ∧
      k.Coprime (orderOf g) ∧ ∀ x : 𝓞 E, (g^k) • x - x ^ p ∈ P.1 := by
  let d := m * (NumberField.discr E).natAbs
  have hd : d ≠ 0 := mul_ne_zero hm (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E))
  choose p e τ h using wf_choose E
  let W := wfWeight d p e
  have hv := wf_fibres d (dvd_mul_left _ _) p e τ h
  have hsum (s : ℝ) (hs : 1 < s) : Summable (W s) := by
    simpa only [Subgroup.mem_top, if_true] using (hv ⊤ s hs).1
  have hlim (H : Subgroup (E ≃ₐ[ℚ] E)) : ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' P, if τ P ∈ H then W s P else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    obtain ⟨c, hc⟩ := wf_deg (IntermediateField.fixedField H) d hd
    refine ⟨_, (hc.const_mul (Nat.card H : ℝ)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold W
    rw [(hv H s hs).2, mul_add]
  obtain ⟨P,hp,s,_,hn⟩ := wf_generator τ W hsum hlim g
  have ht : τ P ∈ Subgroup.zpowers g := hp ▸ Subgroup.mem_zpowers (τ P)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, g^k = τ P := mem_powers_iff_mem_zpowers.mpr ht
  refine ⟨P, p P, k, (h P).1, (h P).2.1, ?_, ?_, ?_⟩
  · intro hpm
    exact hn (if_pos (dvd_mul_of_dvd_left hpm _))
  · apply mem_zpowers_pow_iff.mp
    rw [hk, hp]
    exact Subgroup.mem_zpowers _
  · rw [hk]
    exact (h P).2.2.2

/-! ## Disjoint cyclotomic extensions -/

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

lemma wf_cyclo {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ B]
    (P : RP E) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ m)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    (j : B →ₐ[ℚ] E) (b : B ≃ₐ[ℚ] B) (h : ∀ y, τ (j y) = j (b y)) :
    (p : ZMod m) = (IsCyclotomicExtension.Rat.galEquivZMod m B b).val := by
  let ζ := IsCyclotomicExtension.zeta m ℚ B
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ B
  have hpow := wf_pow_root P p m hp hm hd τ hτ
    (show (j ζ)^m = 1 by rw [← map_pow, hz.pow_eq_one, map_one]) (NeZero.pos m)
  have he : ζ^p = ζ^(IsCyclotomicExtension.Rat.galEquivZMod m B b).val.val := by
    apply j.injective
    change j (ζ^p) = j (ζ^(IsCyclotomicExtension.Rat.galEquivZMod m B b).val.val)
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m B b hz.pow_eq_one]
    rw [map_pow, ← hpow, h]
  have hn := (hz.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.mp he
  rw [← hz.eq_orderOf] at hn
  exact ((ZMod.natCast_eq_natCast_iff _ _ m).mpr hn).trans (ZMod.natCast_zmod_val _)

lemma wf_project {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (P : RP E) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    (i : L →ₐ[ℚ] E) (g : L ≃ₐ[ℚ] L) (h : ∀ y, τ (i y) = i (g y)) :
    ∃ R : RP L, (p : 𝓞 L) ∈ R.1 ∧ ∀ y : 𝓞 L, g • y - y^p ∈ R.1 := by
  letI : P.1.IsMaximal := P.2
  let j := RingOfIntegers.mapRingHom i.toRingHom
  let R := P.1.comap j
  have hR : (p : 𝓞 L) ∈ R := by
    change j (p : 𝓞 L) ∈ P.1
    rwa [map_natCast]
  have hne : R ≠ ⊥ := by
    intro hv
    rw [hv, Ideal.mem_bot] at hR
    exact Nat.cast_ne_zero.mpr hp.ne_zero hR
  have hmax : R.IsMaximal := (Ideal.comap_isPrime j P.1).isMaximal hne
  refine ⟨⟨R,hmax⟩, hR, ?_⟩
  intro y
  have hj : τ • j y = j (g • y) := RingOfIntegers.ext (h (y : L))
  change j (g • y - y^p) ∈ P.1
  rw [map_sub, map_pow, ← hj]
  exact hτ (j y)

/-! ## Passage to a normal closure -/

lemma qc_weak (E : Type) [Field E] [NumberField E] (g : E ≃ₐ[ℚ] E)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ (P : RP E) (p k : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧ ¬ p ∣ m ∧
      k.Coprime (orderOf g) ∧ ∀ x : 𝓞 E, (g^k) • x - x^p ∈ P.1 := by
  letI : IsAlgClosure ℚ (AlgebraicClosure E) := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ E _⟩
  letI : IsGalois ℚ (AlgebraicClosure E) := IsGalois.mk
  let L := IntermediateField.normalClosure ℚ E (AlgebraicClosure E)
  letI : NumberField L := NumberField.of_module_finite ℚ L
  letI : IsGalois ℚ L := IsGalois.normalClosure ℚ E (AlgebraicClosure E)
  let i : E →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ E L
  let σ := g.liftNormal L
  have hσ (x : E) : σ (i x) = i (g x) := g.liftNormal_commutes L x
  have hd : orderOf g ∣ orderOf σ := by
    apply orderOf_dvd_of_pow_eq_one
    refine AlgEquiv.ext fun x => i.injective ?_
    have hh := (wf_pow_restrict i σ g hσ (orderOf σ) x).symm
    rw [pow_orderOf_eq_one,AlgEquiv.one_apply] at hh
    exact hh
  obtain ⟨P, p, k, hp, hP, hpm, hk, hF⟩ := wf_weak L σ m hm
  obtain ⟨Q, hQ, hq⟩ := wf_project P p hp hP (σ ^ k) hF i (g ^ k)
    (wf_pow_restrict i σ g hσ k)
  exact ⟨Q, p, k, hp, hQ, hpm, Nat.Coprime.of_dvd_right hd hk, hq⟩

lemma qc_sup_galois (A B : IntermediateField ℚ ℂ) [NumberField A] [NumberField B]
    [IsGalois ℚ B] (L : Type) [Field L] [NumberField L] (e : L ≃ₐ[ℚ] A) :
    let i := (IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left)).comp e.toAlgHom
    letI : Algebra L ↥(A ⊔ B) := i.toRingHom.toAlgebra
    IsGalois L ↥(A ⊔ B) := by
  let C : IntermediateField ℚ ℂ := A ⊔ B
  let A' : IntermediateField ℚ C := A.restrict le_sup_left
  let B' : IntermediateField ℚ C := B.restrict le_sup_right
  have hs : B' ⊔ A' = ⊤ := by
    apply (IntermediateField.lift_inj (F := C) (B' ⊔ A') ⊤).mp
    rw [IntermediateField.lift_top ℚ C,IntermediateField.lift_sup ℚ C B' A']
    exact (congrArg₂ (· ⊔ ·) (IntermediateField.lift_restrict (show B ≤ C from le_sup_right))
      (IntermediateField.lift_restrict (show A ≤ C from le_sup_left))).trans (sup_comm B A)
  let b : B ≃ₐ[ℚ] B' := IntermediateField.restrictAlgEquiv (show B ≤ C from le_sup_right)
  have hd : FiniteDimensional ℚ B' := Module.Finite.equiv b.toLinearEquiv
  have hg : IsGalois ℚ B' := IsGalois.of_algEquiv b
  letI : IsGalois A' C := @IsGalois.sup_right ℚ _ C _ _ B' A' hg hd hs
  let j : L ≃ₐ[ℚ] A' :=
    e.trans (IntermediateField.restrictAlgEquiv (show A ≤ C from le_sup_left))
  let i : L →ₐ[ℚ] C :=
    (IntermediateField.inclusion (show A ≤ C from le_sup_left)).comp e.toAlgHom
  letI : Algebra L C := i.toRingHom.toAlgebra
  change IsGalois L C
  refine IsGalois.of_equiv_equiv (f := j.symm.toRingEquiv) (g := RingEquiv.refl C) ?_
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := j.surjective x
  change i (j.symm (j y)) = i y
  exact congrArg i (j.symm_apply_apply y)

lemma qc_fixed {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (f : Ideal (𝓞 K)) (P : RP L) (p : ℕ) (hp : p.Prime)
    (hm : (p : 𝓞 L) ∈ P.1) (hd : ¬ p ∣ Ideal.absNorm f)
    (g : L ≃ₐ[K] L) (hg : ∀ x : 𝓞 L, g • x - x^p ∈ P.1) :
    IsCoprime (P.1.under (𝓞 K)) f ∧ Ideal.absNorm (P.1.under (𝓞 K)) = p := by
  letI : P.1.IsMaximal := P.2
  let Q : RP K := ⟨P.1.under (𝓞 K),Ideal.IsMaximal.under _ _⟩
  let i := algebraMap (𝓞 K) (𝓞 L)
  have hq : rn Q = p := by
    apply wf_small Q p hp
    · change i (p : 𝓞 K) ∈ P.1
      rwa [map_natCast]
    · intro x
      have he : g • i x = i x := smul_algebraMap g x
      change i (x - x^p) ∈ P.1
      rw [map_sub, map_pow]
      simpa only [he] using hg (i x)
  refine ⟨Ideal.isCoprime_iff_sup_eq.mpr ?_,hq⟩
  change Q.1 ⊔ f = ⊤
  by_contra hne
  have hle : f ≤ Q.1 := (le_sup_right : f ≤ Q.1 ⊔ f).trans (Q.2.eq_of_le hne le_sup_left).ge
  exact hd (hq ▸ (show rn Q ∣ Ideal.absNorm f from map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)))

lemma qc_embedding (L : Type) [Field L] [NumberField L] :
    ∃ (A : IntermediateField ℚ ℂ) (_ : NumberField A), Nonempty (L ≃ₐ[ℚ] A) := by
  let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := f.equivFieldRange
  let h : FiniteDimensional ℚ f.fieldRange := Module.Finite.equiv e.toLinearEquiv
  exact ⟨f.fieldRange,NumberField.of_module_finite ℚ _,⟨e⟩⟩

lemma qc_order {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (A : IntermediateField ℚ ℂ)
    (e : L ≃ₐ[ℚ] A) (g : L ≃ₐ[K] L) :
    orderOf (e.autCongr (g.restrictScalars ℚ)) = orderOf g := by
  rw [e.autCongr.orderOf_eq]
  exact orderOf_injective (AlgEquiv.restrictScalarsHom ℚ) (AlgEquiv.restrictScalars_injective ℚ) g

/-- Weak Frobenius theorem for cyclic subgroups of a compositum with a
cyclotomic field. The generator may be any relatively prime power. -/
def QCWeak : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L],
    ∀ f : Ideal (𝓞 K), f ≠ ⊥ →
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → m.Coprime M →
    ∀ (g : L ≃ₐ[K] L) (a : (ZMod m)ˣ), orderOf g ∣ orderOf a →
      ∃ (Q : Ideal (𝓞 K)) (k : ℕ), k.Coprime (orderOf a) ∧ IsCoprime Q f ∧
        (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, (g^k) • x - x ^ Ideal.absNorm Q ∈ P) ∧ (Ideal.absNorm Q : ZMod m) = (a^k).val

set_option maxHeartbeats 2000000 in
lemma wf_combine (A B : IntermediateField ℚ ℂ) [NumberField A]
    [NumberField B] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ B]
    (hd : A.LinearDisjoint B) (g : A ≃ₐ[ℚ] A) (a : (ZMod m)ˣ)
    (ho : orderOf g ∣ orderOf a) (v : ℕ) (hv : v ≠ 0) :
    ∃ (P : RP A) (p k : ℕ), p.Prime ∧ (p : 𝓞 A) ∈ P.1 ∧ ¬ p ∣ v ∧
      k.Coprime (orderOf a) ∧ (∀ y : 𝓞 A, (g^k) • y - y ^ p ∈ P.1) ∧
      (p : ZMod m) = (a^k).val := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod m B
  let b := e.symm a
  have hb : orderOf b = orderOf a := e.symm.orderOf_eq a
  obtain ⟨δ, hδ, hg, hb'⟩ := wf_tensor A B hd g b (by rwa [hb])
  let E := A ⊔ B
  letI : NumberField E := { to_charZero := inferInstance,
                             to_finiteDimensional := IntermediateField.finiteDimensional_sup A B }
  obtain ⟨T,p,k,hp,hm,hpm,hk,hτ⟩ := qc_weak E δ (m*v) (mul_ne_zero (NeZero.ne m) hv)
  let i := IntermediateField.inclusion (show A ≤ E from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ E from le_sup_right)
  obtain ⟨P,hP,hu⟩ := wf_project T p hp hm (δ^k) hτ i (g^k)
    (wf_pow_restrict i δ g hg k)
  rw [hδ,hb] at hk
  refine ⟨P,p,k,hp,hP,(fun h => hpm (dvd_mul_of_dvd_right h _)),hk,hu,?_⟩
  have hh := wf_cyclo m T p hp hm (fun h => hpm (dvd_mul_of_dvd_left h _))
    (δ^k) hτ j (b^k) (wf_pow_restrict j δ b hb' k)
  change (p : ZMod m) = (e (b ^ k)).val at hh
  rwa [map_pow, show e b = a from e.apply_symm_apply a] at hh

set_option maxHeartbeats 1600000 in
theorem qc_witness : QCWeak := by
  intro K L _ _ _ _ _ _ f hf
  have hv : Ideal.absNorm f ≠ 0 := fun h => hf (Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨A,ha,⟨e⟩⟩ := qc_embedding L
  letI : NumberField A := ha
  obtain ⟨M,hM,h⟩ := wf_disjoint A
  refine ⟨M,hM,?_⟩
  intro m hm hc g a ho
  obtain ⟨B,hB,hd⟩ := h m hm hc
  letI : NeZero m := ⟨hm.ne'⟩
  letI : IsCyclotomicExtension {m} ℚ B := hB
  letI : NumberField B := { to_charZero := inferInstance,
                             to_finiteDimensional := IsCyclotomicExtension.finite_of_singleton m ℚ B }
  let g' := e.autCongr (g.restrictScalars ℚ)
  have hog : orderOf g' ∣ orderOf a := by unfold g'; rwa [qc_order A e g]
  obtain ⟨P,p,k,hp,hmP,hpm,hk,ht,ha⟩ := wf_combine A B m hd g' a hog (Ideal.absNorm f) hv
  have he (x : A) : g' x = e (g.restrictScalars ℚ (e.symm x)) := rfl
  have he' (x : L) : g' (e x) = e (g.restrictScalars ℚ x) := by rw [he,e.symm_apply_apply]
  obtain ⟨R,hR,hg⟩ := wf_project P p hp hmP (g'^k) ht e.toAlgHom ((g.restrictScalars ℚ)^k)
    (wf_pow_restrict e.toAlgHom g' (g.restrictScalars ℚ) he' k)
  have heq : (g.restrictScalars ℚ)^k = (g^k).restrictScalars ℚ :=
    (map_pow (AlgEquiv.restrictScalarsHom ℚ) g k).symm
  rw [heq] at hg
  obtain ⟨hq,he⟩ := qc_fixed f R p hp hR hpm (g^k) hg
  refine ⟨R.1.under (𝓞 K), k, hk, hq, ⟨R.1,R.2,rfl,?_⟩,?_⟩
  · rw [he]
    exact hg
  · rw [he]
    exact ha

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

/-! ## Lifting Frobenius congruences -/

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

/-! ## The upper index bound -/

/-- Upper index bound after cyclotomic base change. Consider the cyclic
subgroup generated by (g,a) in the compositum. The image of norms from
its fixed field under the pair of ray maps has order at most the order
of this cyclic subgroup. Only primes with a degree-one lift are needed. -/
def QCUpper : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L],
    ∀ (f : Ideal (𝓞 K)) (B : Type) [CommGroup B] [Finite B]
      (φ : Ideal (𝓞 K) → B), f ≠ ⊥ → f ≠ ⊤ → (
      φ 1 = 1 ∧
      (∀ I J, IsCoprime I f → IsCoprime J f → φ (I*J) = φ I * φ J) ∧
      (∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
        φ (Ideal.span {α}) = 1) ∧
      ∀ Q, IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q ∈ P) → φ Q = 1) →
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → m.Coprime M →
    ∀ (g : L ≃ₐ[K] L) (a : (ZMod m)ˣ), orderOf g ∣ orderOf a →
      ∃ S : Subgroup (B × (ZMod m)ˣ), Nat.card S ≤ orderOf a ∧
        ∀ (Q : Ideal (𝓞 K)) (k : ℕ), IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, (g^k) • x - x ^ Ideal.absNorm Q ∈ P) →
          (Ideal.absNorm Q : ZMod m) = (a^k).val → (φ Q, a^k) ∈ S

set_option maxHeartbeats 3000000 in
theorem qc_upper (hL : ubHecke) : QCUpper := by
  intro K L _ _ _ _ _ _ f G _ _ φ hf0 hf hφ
  obtain ⟨h1,hmul,hprin,hs⟩ := hφ
  obtain ⟨A,hA,⟨l⟩⟩ := qc_embedding L
  letI : NumberField A := hA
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
  let g' := l.autCongr (g.restrictScalars ℚ)
  have hog : orderOf g' ∣ orderOf b := by unfold g'; rwa [qc_order A l g,hb]
  obtain ⟨δ,hδ,hg,hb'⟩ := wf_tensor A B hd g' b hog
  let E := A ⊔ B
  letI : NumberField E := { to_charZero := inferInstance,
                             to_finiteDimensional := IntermediateField.finiteDimensional_sup A B }
  have hBG : IsGalois ℚ B := IsCyclotomicExtension.isGalois {m} ℚ B
  let i := IntermediateField.inclusion (show A ≤ E from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ E from le_sup_right)
  letI : Algebra L E := (i.comp l.toAlgHom).toRingHom.toAlgebra
  letI : IsGalois L E := qc_sup_galois A B L l
  let ζ := IsCyclotomicExtension.zeta m ℚ B
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ B
  have hz' : IsPrimitiveRoot (j ζ) m := hz.map_of_injective (f := j) j.injective
  have hfix (x : K) : g.restrictScalars ℚ (algebraMap K L x) = algebraMap K L x := g.commutes x
  have hre (x : L) : δ (algebraMap L E x) = algebraMap L E (g.restrictScalars ℚ x) := by
    have h0 : g' (l x) = l (g.restrictScalars ℚ x) := by
      change l (g.restrictScalars ℚ (l.symm (l x))) = _
      rw [l.symm_apply_apply]
    exact (hg (l x)).trans (congrArg i h0)
  have hstab (u : E ≃ₐ[L] E) (hu : u (j ζ) = j ζ) : u = 1 := by
    have h0 (x : A) : u.restrictScalars ℚ (i x) = i x := by
      obtain ⟨y,rfl⟩ := l.surjective x
      exact u.commutes y
    have ht := ub_stab A B m (u.restrictScalars ℚ) h0 hu
    exact AlgEquiv.ext fun x => DFunLike.congr_fun ht x
  have ha (k : ℕ) : (δ ^ k) (j ζ) = (j ζ) ^ (a ^ k).val.val := by
    refine (wf_pow_restrict j δ b hb' k ζ).trans ?_
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      m B (b^k) hz.pow_eq_one]
    change j (ζ ^ (e (b^k)).val.val) = _
    rw [map_pow e, show e b = a from e.apply_symm_apply a, map_pow j]
  obtain ⟨S,hS,hmem⟩ := ub_cyclic hL E L K G f hf0 hf φ h1 hmul hprin hs m
    (g.restrictScalars ℚ) a hfix δ (hδ.trans hb) hre (j ζ) hz' hstab ha
  refine ⟨S,hS,?_⟩
  rintro Q k hc ⟨P,hp,hq,hx⟩ ht
  have heq : (g.restrictScalars ℚ)^k = (g^k).restrictScalars ℚ :=
    (map_pow (AlgEquiv.restrictScalarsHom ℚ) g k).symm
  exact hmem Q k hc ⟨P,hp,hq,by rw [heq]; exact hx⟩ ht

/-! ## Ambiguous ideal classes -/

section IndexCalculus
variable {X Y : Type} [CommGroup X] [CommGroup Y]
open Subgroup

lemma lb_image (f : X →* Y) (H K : Subgroup X) (h : H ≤ K) :
    (H.map f).relIndex (K.map f) = (H ⊔ (K ⊓ f.ker)).relIndex K := by
  rw [← relIndex_comap, comap_map_eq, ← inf_relIndex_right (H ⊔ f.ker) K,
    sup_inf_assoc_of_le f.ker h, inf_comm f.ker]

lemma lb_fibres (f : X →* Y) (H K : Subgroup X) (h : H ≤ K) :
    H.relIndex (K ⊓ f.ker) * (H.map f).relIndex (K.map f) = H.relIndex K := by
  rw [lb_image f H K h, ← relIndex_sup_left (K ⊓ f.ker) H]
  exact relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_left)

lemma lb_inter (f : X →* Y) (H : Subgroup X) (K : Subgroup Y) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hk⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,hk⟩
  · rintro ⟨⟨y,hy,rfl⟩,hk⟩
    exact ⟨y,⟨hy,hk⟩,rfl⟩

lemma lb_coinvariants (A P : Subgroup X) (d : X →* X)
    (hP : P ≤ A) (hA : A.map d ≤ A) (hstable : P.map d ≤ P) (hf : P.relIndex A ≠ 0) :
    (P ⊔ A.map d).relIndex A = P.relIndex (A ⊓ P.comap d) := by
  have hl : P ≤ A ⊓ P.comap d := le_inf hP (map_le_iff_le_comap.mp hstable)
  have h := relIndex_mul_relIndex P _ A hl inf_le_left
  rw [inf_relIndex_left, relIndex_comap] at h
  have h' := relIndex_mul_relIndex P (P ⊔ A.map d) A le_sup_left (sup_le hP hA)
  rw [relIndex_sup_left,mul_comm] at h'
  have hp : P.relIndex (A.map d) ≠ 0 :=
    fun he => hf (relIndex_eq_zero_of_le_right hA he)
  exact mul_right_cancel₀ hp (h'.trans h.symm)

end IndexCalculus

section CyclicIndices
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

/- X models elements and Y models fractional ideals. The maps D,d
are generator differences. The maps N,n are group norms. -/
set_option maxHeartbeats 1100000 in
lemma lb_fixed_principals (p : X →* Y) (D N : X →* X) (d : Y →* Y) (R Z : Subgroup X)
    (hd : d.comp p = p.comp D) (hz : Z ≤ R ⊓ D.ker)
    (hex : R.map D = R ⊓ N.ker) :
    let U := R ⊓ p.ker
    let V := U ⊓ D.ker
    let W := U ⊓ N.ker
    (Z.map p).relIndex (R.map p ⊓ d.ker) * Z.relIndex V =
      Z.relIndex (R ⊓ D.ker) * (U.map D).relIndex W := by
  intro U V W
  let H := R ⊓ D.ker
  let T := R ⊓ U.comap D
  have hH : H ≤ T := by
    intro x hx
    exact ⟨hx.1,show D x ∈ U by rw [show D x = 1 from hx.2]; exact U.one_mem⟩
  have hu : U ≤ T := by
    intro x hx
    have hv : D x ∈ R.map D := ⟨x,hx.1,rfl⟩
    rw [hex] at hv
    refine ⟨hx.1,hv.1,?_⟩
    change p (D x) = 1
    rw [← MonoidHom.comp_apply, ← hd, MonoidHom.comp_apply, show p x = 1 from hx.2, map_one]
  have ht : T.map p = R.map p ⊓ d.ker := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨⟨x,hx.1,rfl⟩,?_⟩
      change d (p x) = 1
      rw [← MonoidHom.comp_apply,hd,MonoidHom.comp_apply]
      exact hx.2.2
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      have hv : D x ∈ R.map D := ⟨x,hx,rfl⟩
      rw [hex] at hv
      refine ⟨x,⟨hx,hv.1,?_⟩,rfl⟩
      change p (D x) = 1
      rw [← MonoidHom.comp_apply,← hd,MonoidHom.comp_apply]
      exact hy
  have hw : T.map D = W := by
    unfold T W
    rw [lb_inter,hex]
    exact le_antisymm (fun x hx => ⟨hx.2,hx.1.2⟩) (fun x hx => ⟨⟨hx.1.1,hx.2⟩,hx.1⟩)
  have hi : (H.map p).relIndex (T.map p) = (U.map D).relIndex W := by
    have he : T ⊓ p.ker = U :=
      le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hu inf_le_right)
    have hf : T ⊓ D.ker = H :=
      le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hH inf_le_right)
    rw [← hw,lb_image p H T hH,lb_image D U T hu,he,hf,sup_comm]
  have he := lb_fibres p Z H hz
  have hv : H ⊓ p.ker = V := by
    unfold H V U
    exact inf_right_comm _ _ _
  rw [hv] at he
  rw [← ht, ← relIndex_mul_relIndex _ (H.map p) _ (map_mono hz) (map_mono hH),hi,
    mul_right_comm, mul_comm _ (Z.relIndex V),he]

end CyclicIndices

open Subgroup in
set_option maxHeartbeats 1300000 in
lemma lb_obstruction {X Y : Type} [CommGroup X] [CommGroup Y]
    (p : X →* Y) (D N : X →* X) (d n : Y →* Y) (R Z : Subgroup X) (A : Subgroup Y)
    (hd : d.comp p = p.comp D) (hn : n.comp p = p.comp N)
    (ht : A.map d ≤ n.ker) (hex : R.map D = R ⊓ N.ker)
    (hz : Z ≤ R ⊓ D.ker) (hnz : R.map N ≤ Z)
    (hu : ((R ⊓ p.ker).map N).relIndex (R ⊓ p.ker ⊓ D.ker) ≠ 0) :
    let U := R ⊓ p.ker
    let P := R.map p
    (P.map d).relIndex (A.map d ⊓ P) ≤ (U.map N).relIndex (U ⊓ Z) := by
  intro U P
  let T := R ⊓ U.comap N
  have hy : U ≤ T := by
    intro x hx
    have hy : N x ∈ Z := hnz ⟨x,hx.1,rfl⟩
    refine ⟨hx.1,(hz hy).1,?_⟩
    change p (N x) = 1
    rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply,show p x = 1 from hx.2,map_one]
  have ha : A.map d ⊓ P ≤ T.map p := by
    rintro _ ⟨h,⟨x,hx,rfl⟩⟩
    have hy : N x ∈ Z := hnz ⟨x,hx,rfl⟩
    refine ⟨x,⟨hx,(hz hy).1,?_⟩,rfl⟩
    change p (N x) = 1
    rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply]
    exact ht h
  have hb : T.map N ≤ U ⊓ Z := by
    rw [show T = R ⊓ U.comap N from rfl,lb_inter]
    exact le_inf inf_le_right (inf_le_left.trans hnz)
  have hc : T ⊓ N.ker = R.map D := by
    rw [hex]
    refine le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) ?_
    intro x hx
    exact ⟨⟨hx.1,show N x ∈ U by rw [show N x = 1 from hx.2]; exact U.one_mem⟩,hx.2⟩
  have he : T ⊓ p.ker = U :=
    le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) (le_inf hy inf_le_right)
  have heq : (P.map d).relIndex (T.map p) = (U.map N).relIndex (T.map N) := by
    have hh : P.map d = (R.map D).map p := by rw [show P = R.map p from rfl,Subgroup.map_map,Subgroup.map_map,hd]
    rw [hh,lb_image p _ T (hc ▸ (inf_le_left : T ⊓ N.ker ≤ T)),he,
      lb_image N U T hy,hc,sup_comm]
  have h0 : (U.map N).relIndex (U ⊓ Z) ≠ 0 := fun e =>
    hu (relIndex_eq_zero_of_le_right (inf_le_inf_left U (hz.trans inf_le_right)) e)
  have ht0 : (U.map N).relIndex (T.map N) ≠ 0 := fun e =>
    h0 (relIndex_eq_zero_of_le_right hb e)
  exact (relIndex_le_of_le_right ha (heq.trans_ne ht0)).trans
    (heq.le.trans (relIndex_le_of_le_right hb h0))

open Subgroup in
set_option maxHeartbeats 2300000 in
lemma lb_norm_index {X Y : Type} [CommGroup X] [CommGroup Y]
    (p : X →* Y) (D N : X →* X) (d n : Y →* Y) (R Z : Subgroup X) (A : Subgroup Y)
    (hd : d.comp p = p.comp D) (hn : n.comp p = p.comp N)
    (ht : A.map d ≤ n.ker) (ha : A.map d ≤ A) (hB : A.map n ≤ A ⊓ d.ker)
    (hex : R.map D = R ⊓ N.ker)
    (hz : Z ≤ R ⊓ D.ker) (hnz : R.map N ≤ Z)
    (hp : R.map p ≤ A) (hf : (R.map p).relIndex A ≠ 0) (r : ℕ) (hr : 0 < r)
    (hu : ((R ⊓ p.ker).map N).relIndex (R ⊓ p.ker ⊓ D.ker) ≠ 0)
    (hsize : let U := R ⊓ p.ker
             r * (U.map N).relIndex (U ⊓ D.ker) ≤
               Z.relIndex (R ⊓ D.ker) * (U.map D).relIndex (U ⊓ N.ker)) :
    let B := A ⊓ d.ker
    let T := Z.map p ⊔ A.map n
    T ≤ B ∧ T.relIndex B ≠ 0 ∧ r ≤ T.relIndex B := by
  intro B T
  let P := R.map p
  let U := R ⊓ p.ker
  let V := U ⊓ D.ker
  let W := U ⊓ N.ker
  let F := A ⊓ P.comap d
  have hP : P.map d ≤ P := by
    unfold P
    rw [Subgroup.map_map, hd, ← Subgroup.map_map, hex]
    exact map_mono inf_le_left
  have hzP : Z.map p ≤ P ⊓ d.ker := by
    refine le_inf (map_mono (hz.trans inf_le_left)) ?_
    rintro x ⟨y,hy,rfl⟩
    change d (p y) = 1
    rw [← MonoidHom.comp_apply,hd,MonoidHom.comp_apply,show D y = 1 from (hz hy).2,map_one]
  have htB : Z.map p ≤ B := hzP.trans (inf_le_inf_right _ hp)
  have hTB : T ≤ B := sup_le htB hB
  have hF : P ≤ F := le_inf hp (map_le_iff_le_comap.mp hP)
  have hf' : F ⊓ d.ker = B := by
    refine le_antisymm (fun x hx => ⟨hx.1.1,hx.2⟩) ?_
    intro x hx
    exact ⟨⟨hx.1,show d x ∈ P by rw [show d x = 1 from hx.2]; exact P.one_mem⟩,hx.2⟩
  have hc : (Z.map p).relIndex T ≤ P.relIndex F := by
    have hle : P ⊔ A.map d ≤ (Z.map p).comap n := by
      refine sup_le (map_le_iff_le_comap.mp ?_) ?_
      · unfold P
        rw [Subgroup.map_map, hn, ← Subgroup.map_map]
        exact map_mono hnz
      · intro x hx
        change n x ∈ Z.map p
        rw [show n x = 1 from ht hx]
        exact one_mem _
    have h0 : (P ⊔ A.map d).relIndex A ≠ 0 :=
      fun h => hf (relIndex_eq_zero_of_le_left le_sup_left h)
    unfold T F
    rw [relIndex_sup_left, ← relIndex_comap, ← lb_coinvariants A P d hp ha hP hf]
    exact relIndex_le_of_le_left hle h0
  have hm : (Z.map p).relIndex T ≤ P.relIndex B * (U.map N).relIndex (U ⊓ Z) := by
    refine hc.trans ?_
    have he := lb_fibres d P F hF
    unfold F at he
    have he' : A ⊓ P.comap d ⊓ d.ker = B := hf'
    rw [he', lb_inter] at he
    rw [← he]
    exact Nat.mul_le_mul_left _ (lb_obstruction p D N d n R Z A hd hn ht hex hz hnz hu)
  have hi : r * ((U.map N).relIndex (U ⊓ Z) * Z.relIndex V) ≤
      (Z.map p).relIndex (P ⊓ d.ker) * Z.relIndex V := by
    have hnu : U.map N ≤ U ⊓ Z := by
      rintro _ ⟨x,hx,rfl⟩
      have hy := hnz (show N x ∈ R.map N from ⟨x,hx.1,rfl⟩)
      refine ⟨⟨(hz hy).1,?_⟩,hy⟩
      change p (N x) = 1
      rw [← MonoidHom.comp_apply, ← hn, MonoidHom.comp_apply, show p x = 1 from hx.2,map_one]
    have hv : U ⊓ Z ≤ V := inf_le_inf_left _ (hz.trans inf_le_right)
    have he := relIndex_mul_relIndex _ _ _ hnu hv
    have heq : U ⊓ Z = Z ⊓ V :=
      le_antisymm (fun x hx => ⟨hx.2,hv hx⟩) (fun x hx => ⟨hx.2.1,hx.1⟩)
    have he' : (U ⊓ Z).relIndex V = Z.relIndex V := by rw [heq,inf_relIndex_right]
    rw [he'] at he
    rw [he]
    exact hsize.trans_eq (lb_fixed_principals p D N d R Z hd hz hex).symm
  have hekey : 0 < (Z.map p).relIndex (P ⊓ d.ker) * Z.relIndex V :=
    lt_of_lt_of_le (Nat.mul_pos hr (Nat.pos_of_ne_zero hu))
      (hsize.trans_eq (lb_fixed_principals p D N d R Z hd hz hex).symm)
  have he1 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hekey.ne')
  have he2 := left_ne_zero_of_mul hekey.ne'
  have haux : r * (U.map N).relIndex (U ⊓ Z) ≤ (Z.map p).relIndex (P ⊓ d.ker) := by
    rw [← mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_right hi he1
  have haux' : P ⊓ B = P ⊓ d.ker := by unfold B; rw [← inf_assoc,inf_eq_left.mpr hp]
  have htotal : (Z.map p).relIndex T * T.relIndex B =
      (Z.map p).relIndex (P ⊓ d.ker) * P.relIndex B := by
    rw [relIndex_mul_relIndex _ _ _ le_sup_left hTB, ← haux', ← inf_relIndex_right P B]
    exact (relIndex_mul_relIndex _ _ _ (le_inf (hzP.trans inf_le_left) htB) inf_le_right).symm
  have ha0 : P.relIndex B ≠ 0 := fun h => hf (relIndex_eq_zero_of_le_right inf_le_left h)
  have htot : (Z.map p).relIndex T * T.relIndex B ≠ 0 :=
    htotal.trans_ne (mul_ne_zero he2 ha0)
  refine ⟨hTB, right_ne_zero_of_mul htot, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul htot))
  rw [htotal]
  calc
    _ ≤ (P.relIndex B * (U.map N).relIndex (U ⊓ Z)) * r := Nat.mul_le_mul_right _ hm
    _ = r * (U.map N).relIndex (U ⊓ Z) * P.relIndex B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ haux

/-! ## Change of lattice and products of groups -/

section Herbrand
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

def lbIndex (N D : X →* X) (A : Subgroup X) : ℕ :=
  (A.map N).relIndex (A ⊓ D.ker)

def lbRatio (N D : X →* X) (A : Subgroup X) (r s : ℕ) : Prop :=
  lbIndex N D A ≠ 0 ∧ r * lbIndex N D A = s * lbIndex D N A

lemma lb_index_scale (N D : X →* X) (H K : Subgroup X) (h : H ≤ K)
    (ha : H.map N ≤ H ⊓ D.ker) (hb : K.map N ≤ K ⊓ D.ker) :
    lbIndex N D H * (H.relIndex (K ⊓ D.ker) * H.relIndex (K ⊓ N.ker)) =
      lbIndex N D K * H.relIndex K := by
  have he : H ⊓ (K ⊓ D.ker) = H ⊓ D.ker := by rw [← inf_assoc,inf_eq_left.mpr h]
  have he' : H.relIndex (K ⊓ D.ker) = (H ⊓ D.ker).relIndex (K ⊓ D.ker) := by
    rw [← inf_relIndex_right H (K ⊓ D.ker), he]
  unfold lbIndex
  rw [he', ← mul_assoc, relIndex_mul_relIndex _ _ _ ha (inf_le_inf_right _ h),
    ← relIndex_mul_relIndex _ _ _ (map_mono h) hb, ← lb_fibres N H K h]
  ring

lemma lb_ratio_scale (N D : X →* X) (H K : Subgroup X) (h : H ≤ K)
    (ha : H.map N ≤ H ⊓ D.ker) (hb : K.map N ≤ K ⊓ D.ker)
    (ha' : H.map D ≤ H ⊓ N.ker) (hb' : K.map D ≤ K ⊓ N.ker)
    (hf : H.relIndex K ≠ 0) (r s : ℕ) :
    lbRatio N D H r s ↔ lbRatio N D K r s := by
  have he := lb_index_scale N D H K h ha hb
  have he' := lb_index_scale D N H K h ha' hb'
  rw [mul_comm (H.relIndex (K ⊓ N.ker))] at he'
  have hv : H.relIndex (K ⊓ D.ker) * H.relIndex (K ⊓ N.ker) ≠ 0 :=
    mul_ne_zero (fun e => hf (relIndex_eq_zero_of_le_right inf_le_left e))
      (fun e => hf (relIndex_eq_zero_of_le_right inf_le_left e))
  unfold lbRatio
  constructor
  · rintro ⟨h0,hm⟩
    refine ⟨fun h1 => mul_ne_zero h0 hv (he.trans (by rw [h1,zero_mul])),?_⟩
    apply mul_right_cancel₀ hf
    rw [mul_assoc,mul_assoc s,← he,← he',← mul_assoc,hm,mul_assoc]
  · rintro ⟨h0,hm⟩
    refine ⟨fun h1 => mul_ne_zero h0 hf (he.symm.trans (by rw [h1,zero_mul])),?_⟩
    apply mul_right_cancel₀ hv
    rw [mul_assoc,mul_assoc s,he,he',← mul_assoc,hm,mul_assoc]

end Herbrand

section Transport
open Subgroup
variable {X Y : Type} [CommGroup X] [CommGroup Y]

lemma lb_transport (f : X →* Y) (hf : Function.Injective f) (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D) (A : Subgroup X) :
    lbIndex N' D' (A.map f) = lbIndex N D A := by
  have he : D'.ker.comap f = D.ker := by
    ext x
    change D' (f x) = 1 ↔ D x = 1
    rw [← MonoidHom.comp_apply,hD,MonoidHom.comp_apply, ← map_one f, hf.eq_iff]
  unfold lbIndex
  rw [← lb_inter, he, Subgroup.map_map,hN,← Subgroup.map_map, relIndex_map_map_of_injective _ _ hf]

lemma lb_ratio_map (f : X →* Y) (hf : Function.Injective f) (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D) (A : Subgroup X) (r s : ℕ) :
    lbRatio N' D' (A.map f) r s ↔ lbRatio N D A r s := by
  unfold lbRatio
  rw [lb_transport f hf N D N' D' hN hD,lb_transport f hf D N D' N' hD hN]

end Transport

section ScaleByRankOne
open Subgroup

lemma lb_prod_rel {X Y : Type} [CommGroup X] [CommGroup Y]
    (H K : Subgroup X) (I J : Subgroup Y) :
    (H.prod I).relIndex (K.prod J) = H.relIndex K * I.relIndex J := by
  let f := MonoidHom.fst X Y
  let g := MonoidHom.snd X Y
  have he : H.prod I = H.comap f ⊓ I.comap g := by ext x; rfl
  have hf : ((I.comap g) ⊓ K.prod J).map f = K := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2.1
    · intro hx
      exact ⟨(x,1),⟨I.one_mem,hx,J.one_mem⟩,rfl⟩
  have hg : (K.prod J).map g = J := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
    · intro hy
      exact ⟨(1,y),⟨K.one_mem,hy⟩,rfl⟩
  rw [he,← relIndex_inf_mul_relIndex,relIndex_comap,relIndex_comap,hf,hg]

lemma lb_prod_top {X Y : Type} [CommGroup X] [CommGroup Y]
    (N D : X →* X) (M E : Y →* Y) :
    lbIndex (N.prodMap M) (D.prodMap E) ⊤ =
      lbIndex N D ⊤ * lbIndex M E ⊤ := by
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,MonoidHom.range_prodMap,top_inf_eq,MonoidHom.ker_prodMap,lb_prod_rel]
  simp only [← MonoidHom.range_eq_map,top_inf_eq]

abbrev LZ := Multiplicative ℤ

lemma lb_int_index (r : ℕ) :
    lbIndex (powMonoidHom r) (1 : LZ →* LZ) ⊤ = r := by
  have he : (powMonoidHom (α := LZ) r).range.toAddSubgroup =
      AddSubgroup.zmultiples (r : ℤ) := by
    apply SetLike.ext
    intro (x : ℤ)
    change (∃ y : LZ, y ^ r = Multiplicative.ofAdd x) ↔ x ∈ AddSubgroup.zmultiples (r : ℤ)
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨y,h⟩
      refine ⟨y.toAdd,?_⟩
      have h' := congrArg Multiplicative.toAdd h
      simp only [toAdd_pow, nsmul_eq_mul] at h'
      rw [zsmul_eq_mul,mul_comm]
      exact h'
    · rintro ⟨y,h⟩
      refine ⟨Multiplicative.ofAdd y, Multiplicative.toAdd.injective ?_⟩
      simp only [toAdd_pow, nsmul_eq_mul]
      rwa [zsmul_eq_mul,mul_comm] at h
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,MonoidHom.ker_one,top_inf_eq,relIndex_top_right,
    ← index_toAddSubgroup,he]
  exact (Int.index_zmultiples (r : ℤ)).trans (Int.natAbs_natCast _)

lemma lb_int_zero (r : ℕ) (hr : 0 < r) :
    lbIndex (1 : LZ →* LZ) (powMonoidHom r) ⊤ = 1 := by
  apply relIndex_eq_one.mpr
  intro x hx
  have h : x^r = 1 := hx.2
  have ht := congrArg Multiplicative.toAdd h
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul] at ht
  have he : x = 1 := Multiplicative.toAdd.injective
    ((mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hr.ne'))
  rw [he]
  exact one_mem _

end ScaleByRankOne

/-! ## The norm and the generator difference -/

section Operators
variable (G X : Type) [Group G] [Fintype G] [CommGroup X] [MulDistribMulAction G X]

def lbN : X →* X where
  toFun x := ∏ g : G, g • x
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [smul_mul',Finset.prod_mul_distrib]

def lbD (s : G) : X →* X := (MulDistribMulAction.toMonoidHom X s) / MonoidHom.id X

lemma lbN_apply (x : X) : lbN G X x = ∏ g : G, g • x := rfl

lemma lbD_apply (s : G) (x : X) : lbD G X s x = s • x / x := rfl

lemma lbD_mem (s : G) (x : X) : x ∈ (lbD G X s).ker ↔ s • x = x :=
  div_eq_one

lemma lb_invariant (s : G) (x : X) : s • lbN G X x = lbN G X x := by
  rw [lbN_apply, Finset.smul_prod']
  exact Fintype.prod_equiv (Equiv.mulLeft s) _ _ fun g => (mul_smul s g x).symm

lemma lb_translate (s : G) (x : X) : lbN G X (s • x) = lbN G X x := by
  rw [lbN_apply,lbN_apply]
  exact Fintype.prod_equiv (Equiv.mulRight s) _ _ fun g => (mul_smul g s x).symm

lemma lb_stable (s : G) (A : Subgroup X) (h : ∀ g : G, ∀ x ∈ A, g • x ∈ A) :
    A.map (lbN G X) ≤ A ⊓ (lbD G X s).ker ∧ A.map (lbD G X s) ≤ A ⊓ (lbN G X).ker := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨A.prod_mem (fun g _ => h g x hx), (lbD_mem G X s _).mpr (lb_invariant G X s x)⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨A.div_mem (h s x hx) hx, ?_⟩
    change lbN G X (lbD G X s x) = 1
    rw [lbD_apply,map_div,lb_translate,div_eq_one]

lemma lb_fixed (s : G) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (x : X)
    (hx : x ∈ (lbD G X s).ker) (g : G) : g • x = x := by
  obtain ⟨j,rfl⟩ := hs g
  induction j with
  | zero => rw [pow_zero,one_smul]
  | succ j ih => rw [pow_succ',mul_smul,ih,(lbD_mem G X s x).mp hx]

end Operators

/-! ## Permutation modules -/

abbrev LP (ι : Type) := Multiplicative (ι → ℤ)

local instance lbPermAction {G ι : Type} [Group G] [MulAction G ι] :
    MulDistribMulAction G (LP ι) where
  smul g x := Multiplicative.ofAdd (fun i => x.toAdd (g⁻¹ • i))
  one_smul x := by
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd ((1 : G)⁻¹ • i) = x.toAdd i
    rw [inv_one,one_smul]
  mul_smul g h x := by
    apply Multiplicative.toAdd.injective
    funext i
    change x.toAdd ((g*h)⁻¹ • i) = x.toAdd (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev,mul_smul]
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma lb_perm_apply {G ι : Type} [Group G] [MulAction G ι] (g : G) (x : LP ι) (i : ι) :
    (g • x).toAdd i = x.toAdd (g⁻¹ • i) := rfl

section Orbits
variable (G : Type) [Group G] [Fintype G]
    {ι κ : Type} [Fintype ι] [Fintype κ] [MulAction G ι]

private lemma lb_orbit_count (i j : ι) (h : ∃ g : G, g • i = j) :
    Nat.card {g : G // g • i = j} = Nat.card (MulAction.stabilizer G i) := by
  obtain ⟨u,rfl⟩ := h
  apply Nat.card_congr
  exact
    { toFun := fun g => ⟨u⁻¹ * g.1, MulAction.mem_stabilizer_iff.mpr
        (by rw [mul_smul,g.property,inv_smul_smul])⟩
      invFun := fun g => ⟨u*g.1,by rw [mul_smul, MulAction.mem_stabilizer_iff.mp g.property]⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left u g.1)
      right_inv := fun g => Subtype.ext (inv_mul_cancel_left u g.1) }

lemma lb_orbit_sum (π : ι → κ) (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j)
    (i : ι) (x : LP ι) :
    (lbN G (LP ι) x).toAdd i = (Nat.card (MulAction.stabilizer G i) : ℤ) *
      ∑ j : ι, if π j = π i then x.toAdd j else 0 := by
  rw [lbN_apply,toAdd_prod,Finset.sum_apply]
  simp_rw [lb_perm_apply]
  trans ∑ g : G, x.toAdd (g • i)
  · exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
  rw [← Fintype.sum_fiberwise (fun g : G => g • i) (fun g => x.toAdd (g • i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (∑ g : {g : G // g • i = j}, x.toAdd (g.1 • i)) =
      (Nat.card {g : G // g • i = j} : ℤ) * x.toAdd j := by
    trans ∑ _g : {g : G // g • i = j}, x.toAdd j
    · exact Finset.sum_congr rfl fun g _ => congrArg _ g.property
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [he]
  split
  · rename_i h
    rw [lb_orbit_count G i j ((horb i j).mp h.symm)]
  · rename_i h
    haveI : IsEmpty {g : G // g • i = j} :=
      ⟨fun g => h ((horb i j).mpr ⟨g.1,g.property⟩).symm⟩
    simp

end Orbits

section Permutation
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def lbPush (π : ι → κ) (x : LP ι) : LP κ :=
  Multiplicative.ofAdd (fun k => ∑ i : ι, if π i = k then x.toAdd i else 0)

lemma lb_push_val (π : ι → κ) (x : LP ι) (k : κ) :
    (lbPush π x).toAdd k = ∑ i, if π i = k then x.toAdd i else 0 := rfl

lemma lb_push_id (x : LP ι) : lbPush id x = x := by
  apply Multiplicative.toAdd.injective
  funext i
  rw [lb_push_val]
  exact Fintype.sum_ite_eq' i _

lemma lb_push_comp (π : ι → κ) (r : κ → μ) (x : LP ι) :
    lbPush r (lbPush π x) = lbPush (r ∘ π) x := by
  apply Multiplicative.toAdd.injective
  funext i
  simp only [lb_push_val, Function.comp_apply]
  have hh (k : κ) :
      (if r k = i then ∑ j, (if π j = k then x.toAdd j else 0) else 0) =
        ∑ j, if π j = k then (if r k = i then x.toAdd j else 0) else 0 := by
    by_cases h : r k = i <;> simp [h]
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

def lbDelta (i : ι) (a : ℤ) : LP ι :=
  Multiplicative.ofAdd fun j => if i = j then a else 0

lemma lb_push_prod (π : ι → κ) (x : LP ι) :
    lbPush π x = ∏ i : ι, lbDelta (π i) (x.toAdd i) := by
  apply Multiplicative.toAdd.injective
  funext k
  rw [lb_push_val,toAdd_prod,Finset.sum_apply]
  rfl

lemma lb_delta_translate {G : Type} [Group G] [MulAction G ι] (g : G) (i : ι) (a : ℤ) :
    g • lbDelta i a = lbDelta (g • i) a := by
  apply Multiplicative.toAdd.injective
  funext j
  rw [lb_perm_apply]
  change (if i = g⁻¹ • j then a else 0) = (if g • i = j then a else 0)
  rw [eq_inv_smul_iff]

end Permutation

lemma lb_trivial_delta {G X Y : Type} [Group G] [Fintype G] [CommGroup X] [MulDistribMulAction G X]
    [CommGroup Y] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g) (φ : X →* Y)
    (h : (lbD G X s).range ≤ φ.ker) (g : G) (x : X) : φ (g • x) = φ x := by
  obtain ⟨n,rfl⟩ := hs g
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih =>
    have he : φ (lbD G X s (s^n • x)) = 1 := h ⟨_,rfl⟩
    rw [lbD_apply,map_div,div_eq_one] at he
    rw [pow_succ',mul_smul,he,ih]

set_option maxHeartbeats 1000000 in
lemma lb_perm_one (G : Type) [Group G] [Fintype G] {ι κ : Type} [Fintype ι] [Fintype κ]
    [MulAction G ι] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g)
    (π : ι → κ) (r : κ → ι) (hr : ∀ k, π (r k) = k)
    (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j) :
    lbIndex (lbD G (LP ι) s) (lbN G (LP ι)) ⊤ = 1 := by
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,top_inf_eq,Subgroup.relIndex_eq_one]
  intro x hx
  have hp : lbPush π x = 1 := by
    apply Multiplicative.toAdd.injective
    funext k
    have he := lb_orbit_sum G π horb (r k) x
    rw [show lbN G (LP ι) x = 1 from hx,hr] at he
    have h0 : (Nat.card (MulAction.stabilizer G (r k)) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact (mul_eq_zero.mp he.symm).resolve_left h0
  let J := (lbD G (LP ι) s).range
  let φ := QuotientGroup.mk' J
  have hφ : J ≤ φ.ker := (QuotientGroup.ker_mk' J).ge
  have he : φ (lbPush (r ∘ π) x) = φ (lbPush id x) := by
    rw [lb_push_prod,lb_push_prod,map_prod,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨g,hg⟩ := (horb i (r (π i))).mp (hr (π i)).symm
    rw [Function.comp_apply,id_eq,← hg,← lb_delta_translate]
    exact lb_trivial_delta s hs φ hφ g _
  rw [← lb_push_comp, hp, lb_push_id, show lbPush r 1 = 1 from by
    apply Multiplicative.toAdd.injective
    funext i
    rw [lb_push_val]
    simp, map_one] at he
  exact (QuotientGroup.eq_one_iff x).mp he.symm

set_option maxHeartbeats 1500000 in
lemma lb_perm_zero (G : Type) [Group G] [Fintype G] {ι κ : Type} [Fintype ι] [Fintype κ]
    [MulAction G ι] (s : G) (hs : ∀ g, ∃ j : ℕ, s^j = g)
    (π : ι → κ) (r : κ → ι) (hr : ∀ k, π (r k) = k)
    (horb : ∀ i j, π i = π j ↔ ∃ g : G, g • i = j) :
    lbIndex (lbN G (LP ι)) (lbD G (LP ι) s) ⊤ =
      ∏ k : κ, Nat.card (MulAction.stabilizer G (r k)) := by
  let e (k : κ) := Nat.card (MulAction.stabilizer G (r k))
  let V := Multiplicative ((k : κ) → ZMod (e k))
  let f : LP ι →* V :=
    { toFun := fun x => Multiplicative.ofAdd fun k => (x.toAdd (r k) : ZMod (e k))
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext k
        exact Int.cast_zero
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        funext k
        exact Int.cast_add _ _ }
  let H := (lbD G (LP ι) s).ker
  let N := lbN G (LP ι)
  have hf : H.map f = ⊤ := by
    apply top_unique
    intro y _
    choose c hc using fun k => ZMod.intCast_surjective (y.toAdd k)
    let x : LP ι := Multiplicative.ofAdd (fun i => c (π i))
    refine ⟨x,(lbD_mem G _ s x).mpr ?_,?_⟩
    · apply Multiplicative.toAdd.injective
      funext i
      change c (π (s⁻¹ • i)) = c (π i)
      rw [← (horb i (s⁻¹ • i)).mpr ⟨s⁻¹,rfl⟩]
    · apply Multiplicative.toAdd.injective
      funext k
      change (c (π (r k)) : ZMod (e k)) = y.toAdd k
      rw [hr,hc]
  have hz (x : LP ι) : x ∈ f.ker ↔ ∀ k, (e k : ℤ) ∣ x.toAdd (r k) := by
    constructor
    · intro h k
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrArg (fun y : V => y.toAdd k) (show f x = 1 from h)
    · intro h
      apply Multiplicative.toAdd.injective
      funext k
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
  have hor (x : LP ι) (hx : x ∈ H) (i : ι) : x.toAdd i = x.toAdd (r (π i)) := by
    obtain ⟨g,hg⟩ := (horb (r (π i)) i).mp (hr (π i))
    have hh := lb_perm_apply g⁻¹ x (r (π i))
    rwa [lb_fixed G _ s hs x hx,inv_inv,hg,eq_comm] at hh
  have hn (x : LP ι) (k : κ) : (N x).toAdd (r k) =
      (e k : ℤ) * (lbPush π x).toAdd k := by
    rw [lb_push_val]
    simpa only [hr] using lb_orbit_sum G π horb (r k) x
  have hN (x : LP ι) : N x ∈ H := (lbD_mem G _ s _).mpr (lb_invariant G _ s x)
  have he : N.range = f.ker ⊓ H := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(hz _).mpr fun k => ⟨_,hn y k⟩,hN y⟩
    · intro h
      choose c hc using (hz x).mp h.1
      let y := lbPush r (Multiplicative.ofAdd c)
      have hy : lbPush π y = Multiplicative.ofAdd c := by
        unfold y
        rw [lb_push_comp, show π ∘ r = id from funext hr, lb_push_id]
      refine ⟨y,?_⟩
      apply Multiplicative.toAdd.injective
      funext i
      rw [hor (N y) (hN y) i, hor x h.2 i, hn,hy,hc]
      rfl
  unfold lbIndex
  rw [← MonoidHom.range_eq_map,top_inf_eq]
  change N.range.relIndex H = _
  rw [he, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker,hf,
    Nat.card_congr (Subgroup.topEquiv (G := V)).toEquiv]
  change Nat.card ((k : κ) → ZMod (e k)) = _
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun k _ => Nat.card_zmod _

/-! ## The logarithmic embedding of units -/

local instance lbUnitsAction {K L : Type} [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ := Units.mulDistribMulActionRight

lemma lb_unit_smul {K L : Type} [Field K] [Field L] [Algebra K L] (g : L ≃ₐ[K] L)
    (u : (𝓞 L)ˣ) : ((g • u : (𝓞 L)ˣ) : L) = g (u : L) := rfl

def lbLog {L : Type} [Field L] (w : InfinitePlace L) : (𝓞 L)ˣ →* Multiplicative ℝ where
  toFun u := Multiplicative.ofAdd (Real.log (w (u : L)))
  map_one' := by
    change Multiplicative.ofAdd (Real.log (w 1)) = 1
    rw [map_one,Real.log_one]
    rfl
  map_mul' := by
    intro a b
    change Multiplicative.ofAdd (Real.log (w ((a : L) * (b : L)))) =
      Multiplicative.ofAdd (Real.log (w (a : L)) + Real.log (w (b : L)))
    rw [map_mul, Real.log_mul (Units.pos_at_place a w).ne' (Units.pos_at_place b w).ne']

set_option maxHeartbeats 1000000 in
lemma lb_choose_units (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ b : InfinitePlace L → (𝓞 L)ˣ, (∀ g : L ≃ₐ[K] L, ∀ v, g • b v = b (g • v)) ∧
      ∀ w v : InfinitePlace L, w ≠ v → Real.log (w (b v : L)) < 0 := by
  choose u hu using Units.dirichletUnitTheorem.exists_unit L
  let b := fun v : InfinitePlace L => ∏ g : L ≃ₐ[K] L, g • u (g⁻¹ • v)
  refine ⟨b, ?_, ?_⟩
  · intro g v
    unfold b
    rw [Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ ?_
    intro a
    change g • a • u (a⁻¹ • v) = (g*a) • u ((g*a)⁻¹ • g • v)
    rw [mul_inv_rev,mul_smul,mul_smul,inv_smul_smul]
  · intro w v hv
    change ((lbLog w) (b v)).toAdd < 0
    unfold b
    rw [map_prod,toAdd_prod]
    refine Finset.sum_neg (fun g _ => ?_) Finset.univ_nonempty
    have hw : g⁻¹ • w ≠ g⁻¹ • v := fun h => hv ((MulAction.bijective g⁻¹).1 h)
    change Real.log (w ((g • u (g⁻¹ • v) : (𝓞 L)ˣ) : L)) < 0
    rw [lb_unit_smul]
    exact hu _ _ hw

lemma lb_matrix {ι : Type} [Fintype ι] (A : ι → ι → ℝ)
    (hneg : ∀ w v, w ≠ v → A w v < 0) (hzero : ∀ v, ∑ w, A w v = 0)
    (c : ι → ℤ) (hc : ∑ v, c v = 0) (h : ∀ w, ∑ v, A w v * (c v : ℝ) = 0) :
    c = 0 := by
  by_cases hle : ∀ v, c v ≤ 0
  · funext v
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hle i)).mp hc v (Finset.mem_univ v)
  obtain ⟨p, hp⟩ := not_forall.mp hle
  have hp' : 0 < c p := lt_of_not_ge hp
  have hn : ∃ q, c q < 0 := by
    by_contra! hnn
    have hpos : 0 < ∑ v, c v :=
      Finset.sum_pos' (fun i _ => hnn i) ⟨p, Finset.mem_univ p, hp'⟩
    exact hpos.ne' hc
  obtain ⟨q, hq⟩ := hn
  let D := Finset.univ.filter fun v => 0 < c v
  have hD (v : ι) : v ∈ D ↔ 0 < c v := by simp [D]
  have hqD : q ∈ Dᶜ := Finset.mem_compl.mpr (fun hq' => hq.not_gt ((hD q).mp hq'))
  -- In each positive column the complementary row sum is strictly negative.
  have hpos (v : ι) (hv : 0 < c v) : 0 < (∑ w ∈ D, A w v) * (c v : ℝ) := by
    have hneg' : (∑ w ∈ Dᶜ, A w v) < 0 := by
      refine Finset.sum_neg ?_ ⟨q, hqD⟩
      intro w hw
      exact hneg w v (fun e => Finset.mem_compl.mp hw (e.symm ▸ (hD v).mpr hv))
    have hsum := (Finset.sum_add_sum_compl D (fun w => A w v)).trans (hzero v)
    rw [eq_neg_iff_add_eq_zero.mpr hsum]
    exact mul_pos (neg_pos.mpr hneg') (by exact_mod_cast hv)
  have htotal : 0 < ∑ v, (∑ w ∈ D, A w v) * (c v : ℝ) := by
    refine Finset.sum_pos' ?_ ⟨p, Finset.mem_univ p, hpos p hp'⟩
    intro v _
    by_cases hv : 0 < c v
    · exact (hpos v hv).le
    refine mul_nonneg_of_nonpos_of_nonpos (Finset.sum_nonpos ?_) ?_
    · intro w hw
      exact (hneg w v (fun e => hv (e ▸ (hD w).mp hw))).le
    · exact_mod_cast le_of_not_gt hv
  simp_rw [Finset.sum_mul] at htotal
  rw [Finset.sum_comm] at htotal
  exact (htotal.ne' (Finset.sum_eq_zero fun w _ => h w)).elim

def lbUnitsMap {L : Type} [Field L] [NumberField L] (b : InfinitePlace L → (𝓞 L)ˣ) :
    LP (InfinitePlace L) →* ((𝓞 L)ˣ × LZ) where
  toFun x := (∏ v, b v ^ (x.toAdd v), Multiplicative.ofAdd (∑ v, x.toAdd v))
  map_one' := by
    apply Prod.ext
    · change (∏ v, b v ^ (0 : ℤ)) = 1
      simp
    · change Multiplicative.ofAdd (∑ _ : InfinitePlace L, (0 : ℤ)) = 1
      rw [Finset.sum_const_zero]
      rfl
  map_mul' := by
    intro x y
    apply Prod.ext
    · change (∏ v, b v ^ (x.toAdd v + y.toAdd v)) =
        (∏ v, b v ^ (x.toAdd v)) * (∏ v, b v ^ (y.toAdd v))
      simp only [zpow_add,Finset.prod_mul_distrib]
    · change Multiplicative.ofAdd (∑ v, (x.toAdd v + y.toAdd v)) =
        Multiplicative.ofAdd ((∑ v, x.toAdd v) + (∑ v, y.toAdd v))
      rw [Finset.sum_add_distrib]

lemma lb_units_inj (L : Type) [Field L] [NumberField L] (b : InfinitePlace L → (𝓞 L)ˣ)
    (hb : ∀ w v : InfinitePlace L, w ≠ v → Real.log (w (b v : L)) < 0) :
    Function.Injective (lbUnitsMap b) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro x hx
  have he : lbUnitsMap b x = 1 := hx
  have hc : (∑ v, x.toAdd v) = 0 := congrArg (fun p => p.2.toAdd) he
  have hu : (∏ v, b v ^ x.toAdd v) = 1 := congrArg Prod.fst he
  let A := fun w v : InfinitePlace L => (w.mult : ℝ) * Real.log (w (b v : L))
  have hneg (w v : InfinitePlace L) (h : w ≠ v) : A w v < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast w.mult_pos) (hb w v h)
  have hz (v : InfinitePlace L) : ∑ w, A w v = 0 := Units.sum_mult_mul_log (b v)
  have heq (w : InfinitePlace L) : ∑ v, A w v * (x.toAdd v : ℝ) = 0 := by
    have hs := congrArg (lbLog w) hu
    rw [map_prod,map_one] at hs
    have hs' := congrArg Multiplicative.toAdd hs
    simp only [map_zpow,toAdd_prod,toAdd_zpow,zsmul_eq_mul,toAdd_one] at hs'
    calc
      _ = (w.mult : ℝ) * (∑ v, (x.toAdd v : ℝ) * (lbLog w (b v)).toAdd) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        change (w.mult : ℝ) * Real.log (w (b v : L)) * (x.toAdd v : ℝ) =
          (w.mult : ℝ) * ((x.toAdd v : ℝ) * Real.log (w (b v : L)))
        ring
      _ = 0 := by rw [hs',mul_zero]
  exact Multiplicative.toAdd.injective (lb_matrix A hneg hz x.toAdd hc heq)

lemma lb_units_equivariant (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (b : InfinitePlace L → (𝓞 L)ˣ)
    (hb : ∀ g : L ≃ₐ[K] L, ∀ v, g • b v = b (g • v))
    (g : L ≃ₐ[K] L) (x : LP (InfinitePlace L)) :
    lbUnitsMap b (g • x) = (g • (lbUnitsMap b x).1,(lbUnitsMap b x).2) := by
  apply Prod.ext
  · change (∏ v, b v ^ ((g • x).toAdd v)) = g • (∏ v, b v ^ x.toAdd v)
    rw [Finset.smul_prod']
    symm
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun v => ?_
    change g • b v ^ x.toAdd v = b (g • v) ^ ((g • x).toAdd (g • v))
    rw [lb_perm_apply,inv_smul_smul,smul_zpow',hb]
  · apply Multiplicative.toAdd.injective
    change (∑ v, (g • x).toAdd v) = ∑ v, x.toAdd v
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun v => rfl)

private lemma lb_fg_range {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] (f : A →+ B) (hf : Function.Injective f)
    (hr : Module.finrank ℤ A = Module.finrank ℤ B) : f.range.index ≠ 0 := by
  have hi : Function.Injective f.toIntLinearMap := hf
  have hq : Module.finrank ℤ (B ⧸ f.toIntLinearMap.range) = 0 := by
    have h := f.toIntLinearMap.range.finrank_quotient_add_finrank
    rw [LinearMap.finrank_range_of_inj hi, hr] at h
    exact Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  have hfin : Finite (B ⧸ f.toIntLinearMap.range) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq)
  rw [AddSubgroup.index_ne_zero_iff_finite]
  exact hfin

private lemma lb_fg_prod (B : Type) [AddCommGroup B] [Module.Finite ℤ B] :
    Module.finrank ℤ (B × ℤ) = 1 + Module.finrank ℤ B := by
  have h := (LinearMap.snd ℤ B ℤ).ker.finrank_quotient_add_finrank
  have e := LinearMap.quotKerEquivOfSurjective (LinearMap.snd ℤ B ℤ)
    LinearMap.snd_surjective
  have hi : Function.Injective (LinearMap.inl ℤ B ℤ) := LinearMap.inl_injective
  rw [e.finrank_eq, LinearMap.ker_snd, LinearMap.finrank_range_of_inj hi,
    Module.finrank_self] at h
  exact h.symm

lemma lb_fg (L : Type) [Field L] [NumberField L]
    (f : Multiplicative (InfinitePlace L → ℤ) →* ((𝓞 L)ˣ × Multiplicative ℤ))
    (hf : Function.Injective f) : f.range.index ≠ 0 := by
  let e : Additive ((𝓞 L)ˣ × Multiplicative ℤ) ≃ₗ[ℤ] (Additive (𝓞 L)ˣ × ℤ) :=
    ((AddEquiv.prodAdditive (𝓞 L)ˣ (Multiplicative ℤ)).trans
      ((AddEquiv.refl _).prodCongr (AddEquiv.additiveMultiplicative ℤ))).toIntLinearEquiv
  let d : Additive (Multiplicative (InfinitePlace L → ℤ)) ≃ₗ[ℤ] (InfinitePlace L → ℤ) :=
    (AddEquiv.additiveMultiplicative _).toIntLinearEquiv
  letI : Module.Finite ℤ (Additive ((𝓞 L)ˣ × Multiplicative ℤ)) :=
    Module.Finite.equiv e.symm
  have hi : Function.Injective (MonoidHom.toAdditive f) := by
    rw [MonoidHom.coe_toAdditive]
    exact Additive.ofMul.injective.comp (hf.comp Additive.toMul.injective)
  rw [← Subgroup.index_toAddSubgroup, ← MonoidHom.coe_toAdditive_range]
  apply lb_fg_range _ hi
  rw [d.finrank_eq, e.finrank_eq, Module.finrank_fintype_fun_eq_card, lb_fg_prod,
    NumberField.Units.finrank_eq, NumberField.Units.rank]
  have hp : 0 < Fintype.card (InfinitePlace L) := Fintype.card_pos
  omega

section RatioImage
variable {X Y : Type} [CommGroup X] [CommGroup Y]

lemma lb_ratio_range (f : X →* Y) (hf : Function.Injective f) (hfi : f.range.index ≠ 0)
    (N D : X →* X) (N' D' : Y →* Y)
    (hN : N'.comp f = f.comp N) (hD : D'.comp f = f.comp D)
    (h1 : ∀ y, D' (N' y) = 1) (h2 : ∀ y, N' (D' y) = 1)
    (r s : ℕ) (h : lbRatio N D ⊤ r s) : lbRatio N' D' ⊤ r s := by
  have hn : f.range.map N' ≤ f.range ⊓ D'.ker := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨⟨N x,DFunLike.congr_fun hN.symm x⟩,h1 _⟩
  have hd : f.range.map D' ≤ f.range ⊓ N'.ker := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨⟨D x,DFunLike.congr_fun hD.symm x⟩,h2 _⟩
  have hn' : (⊤ : Subgroup Y).map N' ≤ ⊤ ⊓ D'.ker := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨trivial,h1 y⟩
  have hd' : (⊤ : Subgroup Y).map D' ≤ ⊤ ⊓ N'.ker := by
    rintro _ ⟨y,_,rfl⟩
    exact ⟨trivial,h2 y⟩
  have hi : f.range.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
  apply (lb_ratio_scale N' D' _ _ le_top hn hn' hd hd' hi r s).mp
  rw [MonoidHom.range_eq_map]
  exact (lb_ratio_map f hf N D N' D' hN hD ⊤ r s).mpr h

end RatioImage

set_option maxHeartbeats 1500000 in
lemma lb_plus (G : Type) [Group G] [Fintype G] (s : G)
    (X Y : Type) [CommGroup X] [CommGroup Y] [MulDistribMulAction G X]
    [MulDistribMulAction G Y] (f : X →* Y × LZ) (hf : Function.Injective f)
    (hfi : f.range.index ≠ 0) (he : ∀ g : G, ∀ x, f (g • x) = (g • (f x).1,(f x).2))
    (a : ℕ) (h : lbRatio (lbN G X) (lbD G X s) ⊤ 1 a) :
    lbRatio (lbN G Y) (lbD G Y s) ⊤ (Nat.card G) a := by
  let N := (lbN G Y).prodMap (powMonoidHom (α := LZ) (Nat.card G))
  let D := (lbD G Y s).prodMap (1 : LZ →* LZ)
  have hN : N.comp f = f.comp (lbN G X) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,lbN_apply,map_prod]
    simp_rw [he]
    apply Prod.ext
    · rw [Prod.fst_prod]
      rfl
    · rw [Prod.snd_prod,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]
      rfl
  have hD : D.comp f = f.comp (lbD G X s) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,lbD_apply,map_div,he]
    apply Prod.ext
    · rfl
    · change (1 : LZ) = (f x).2 / (f x).2
      exact (div_eq_one.mpr rfl).symm
  have h1 (y : Y × LZ) : D (N y) = 1 := by
    apply Prod.ext
    · exact (lbD_mem G Y s _).mpr (lb_invariant G Y s y.1)
    · rfl
  have h2 (y : Y × LZ) : N (D y) = 1 := by
    apply Prod.ext
    · change lbN G Y (lbD G Y s y.1) = 1
      rw [lbD_apply,map_div,lb_translate,div_eq_one]
    · exact one_pow _
  have hh := lb_ratio_range f hf hfi _ _ N D hN hD h1 h2 1 a h
  unfold lbRatio N D at hh
  rw [lb_prod_top,lb_prod_top,lb_int_index,lb_int_zero _ Nat.card_pos,mul_one,one_mul] at hh
  exact ⟨left_ne_zero_of_mul hh.1, (mul_comm _ _).trans hh.2⟩

/-! ## The unit index and ramified real places -/

abbrev LBRam (K L : Type) [Field K] [Field L] [Algebra K L] :=
  {v : InfinitePlace K // ¬ v.IsUnramifiedIn L}

set_option maxHeartbeats 1200000 in
lemma lb_place_ratio (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    lbRatio (lbN (L ≃ₐ[K] L) (LP (InfinitePlace L)))
      (lbD (L ≃ₐ[K] L) (LP (InfinitePlace L)) s) ⊤ 1 (2 ^ Nat.card (LBRam K L)) := by
  let π (w : InfinitePlace L) := w.comap (algebraMap K L)
  obtain ⟨r,hr⟩ : ∃ r : InfinitePlace K → InfinitePlace L, ∀ v, π (r v) = v :=
    Function.surjective_iff_hasRightInverse.mp (InfinitePlace.comap_surjective (k := K) (K := L))
  have horb (i j : InfinitePlace L) : π i = π j ↔ ∃ g : L ≃ₐ[K] L, g • i = j :=
    InfinitePlace.mem_orbit_iff.symm
  have he (v : InfinitePlace K) :
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) (r v)) =
      if v.IsUnramifiedIn L then 1 else 2 := by
    have hi : v.IsUnramifiedIn L ↔ (r v).IsUnramified K := by
      have hh := InfinitePlace.isUnramifiedIn_comap (k := K) (w := r v)
      rwa [show (r v).comap (algebraMap K L) = v from hr v] at hh
    rw [InfinitePlace.card_stabilizer, ← hi]
  unfold lbRatio
  rw [lb_perm_zero _ s hs π r hr horb,lb_perm_one _ s hs π r hr horb]
  simp_rw [he]
  rw [Finset.prod_ite (fun _ => 1) (fun _ => 2),Finset.prod_const,Finset.prod_const,
    one_pow,one_mul,one_mul,mul_one]
  have hc : Nat.card (LBRam K L) =
      (Finset.univ.filter (fun v : InfinitePlace K => ¬ v.IsUnramifiedIn L)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hc]
  exact ⟨by positivity,rfl⟩

lemma lb_units_ratio (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    lbRatio (lbN (L ≃ₐ[K] L) (𝓞 L)ˣ)
      (lbD (L ≃ₐ[K] L) (𝓞 L)ˣ s) ⊤ (Nat.card (L ≃ₐ[K] L)) (2 ^ Nat.card (LBRam K L)) := by
  obtain ⟨b,hb,hn⟩ := lb_choose_units K L
  have hi := lb_units_inj L b hn
  exact lb_plus (L ≃ₐ[K] L) s _ _ (lbUnitsMap b) hi (lb_fg L _ hi)
    (lb_units_equivariant K L b hb) _ (lb_place_ratio K L s hs)

section UnitIncl
variable (L : Type) [Field L] [NumberField L]

abbrev LBJ := (FractionalIdeal (𝓞 L)⁰ L)ˣ

def lbP : Lˣ →* LBJ L := toPrincipalIdeal (𝓞 L) L

def lbUnitIncl : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom

lemma lb_incl_inj : Function.Injective (lbUnitIncl L) :=
  Units.map_injective (show Function.Injective ((algebraMap (𝓞 L) L).toMonoidHom) from
    Subtype.val_injective)

lemma lb_incl_range : (lbUnitIncl L).range = (lbP L).ker := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    apply toPrincipalIdeal_eq_iff.mpr
    change FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L u) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  · intro hx
    have hi (z : Lˣ) (hz : z ∈ (lbP L).ker) :
        ∃ a : 𝓞 L, algebraMap (𝓞 L) L a = z := by
      apply (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mp
      exact FractionalIdeal.spanSingleton_le_iff_mem.mp (toPrincipalIdeal_eq_iff.mp hz).le
    obtain ⟨a,ha⟩ := hi x hx
    obtain ⟨b,hb⟩ := hi x⁻¹ ((lbP L).ker.inv_mem hx)
    have hab : a * b = 1 := by
      apply (IsFractionRing.injective (𝓞 L) L)
      rw [map_mul,map_one,ha,hb,Units.mul_inv]
    exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩, Units.ext ha⟩

def lbContains (f : Ideal (𝓞 L)) (R : Subgroup Lˣ) : Prop :=
  ∀ (x : Lˣ) (a : 𝓞 L), (a : L) = x → a - 1 ∈ f → (∀ τ : L →+* ℝ, 0 < τ x) → x ∈ R

lemma lb_unit_index (f : Ideal (𝓞 L)) (hf : f ≠ ⊥) (R : Subgroup Lˣ)
    (hR : lbContains L f R) : (R ⊓ (lbP L).ker).relIndex (lbP L).ker ≠ 0 := by
  rw [Subgroup.inf_relIndex_right,← lb_incl_range,← Subgroup.index_comap]
  letI : Finite (𝓞 L ⧸ f) := f.finiteQuotientOfFreeOfNeBot hf
  let t := Nat.card (𝓞 L ⧸ f)ˣ
  have ht : 0 < t := Nat.card_pos
  let F := Units.map (Ideal.Quotient.mk f).toMonoidHom
  have hm : (powMonoidHom (α := (𝓞 L)ˣ) (t*2)).range ≤ R.comap (lbUnitIncl L) := by
    rintro _ ⟨u,rfl⟩
    change lbUnitIncl L (u ^ (t*2)) ∈ R
    refine hR _ ↑(u ^ (t*2)) rfl ?_ ?_
    · apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [map_sub,map_one,sub_eq_zero]
      change (F (u ^ (t*2)) : (𝓞 L ⧸ f)) = 1
      rw [map_pow,pow_mul, show F u ^ t = 1 from pow_card_eq_one',one_pow,Units.val_one]
    · intro τ
      rw [pow_mul,map_pow,Units.val_pow_eq_pow_val,map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero τ).mpr (Units.ne_zero _))
  letI : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have hi := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 L)ˣ
    (n := t*2) (by positivity)
  rw [← Subgroup.relIndex_top_right]
  intro he
  have he' := Subgroup.relIndex_eq_zero_of_le_left hm he
  rw [Subgroup.relIndex_top_right] at he'
  exact hi.index_ne_zero he'

end UnitIncl

lemma lb_operators {G X Y : Type} [Group G] [Fintype G] [CommGroup X] [CommGroup Y]
    [MulDistribMulAction G X] [MulDistribMulAction G Y] (s : G) (f : X →* Y)
    (h : ∀ (g : G) x, g • f x = f (g • x)) :
    (lbN G Y).comp f = f.comp (lbN G X) ∧ (lbD G Y s).comp f = f.comp (lbD G X s) := by
  constructor
  · ext x
    simp only [MonoidHom.comp_apply,lbN_apply,map_prod,h]
  · ext x
    simp only [MonoidHom.comp_apply,lbD_apply,map_div,h]

section RelUnits
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma lb_incl_smul (g : L ≃ₐ[K] L) (x : (𝓞 L)ˣ) :
    g • lbUnitIncl L x = lbUnitIncl L (g • x) := Units.ext rfl

lemma lb_rel_ratio (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup Lˣ) (hR : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ R, g • x ∈ R)
    (f : Ideal (𝓞 L)) (hf : f ≠ ⊥) (hc : lbContains L f R) :
    lbRatio (lbN (L ≃ₐ[K] L) Lˣ) (lbD (L ≃ₐ[K] L) Lˣ s)
      (R ⊓ (lbP L).ker) (Nat.card (L ≃ₐ[K] L)) (2 ^ Nat.card (LBRam K L)) := by
  have hk (g : L ≃ₐ[K] L) : ∀ x ∈ (lbP L).ker, g • x ∈ (lbP L).ker := by
    rw [← lb_incl_range]
    rintro _ ⟨u,rfl⟩
    exact ⟨g • u,(lb_incl_smul K L g u).symm⟩
  have ha := lb_stable _ _ s (R ⊓ (lbP L).ker) fun g x hx => ⟨hR g x hx.1,hk g x hx.2⟩
  have hb := lb_stable _ _ s (lbP L).ker hk
  apply (lb_ratio_scale _ _ _ _ inf_le_right ha.1 hb.1 ha.2 hb.2
    (lb_unit_index L f hf R hc) _ _).mpr
  rw [← lb_incl_range,MonoidHom.range_eq_map]
  obtain ⟨hN,hD⟩ := lb_operators s (lbUnitIncl L) (lb_incl_smul K L)
  exact (lb_ratio_map _ (lb_incl_inj L) _ _ _ _ hN hD ⊤ _ _).mpr (lb_units_ratio K L s hs)

end RelUnits

/-! ## Norm signs and approximation -/

open scoped ComplexConjugate in
private lemma qc_field_norm_pos {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (x : F) (hx : x ≠ 0)
    (σ : K →+* ℝ)
    (hp : ∀ τ : F →+* ℝ, τ.comp (algebraMap K F) ≠ σ) :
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
      exfalso
      apply hp hr.embedding
      ext x
      apply Complex.ofReal_injective
      exact (hr.coe_embedding_apply _).trans ((τ.commutes x).trans (hσ x))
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

private lemma lb_sign_approx (K : Type) [Field K] [NumberField K]
    (s : (K →+* ℝ) → Prop) :
    ∃ y : K, ∀ τ : K →+* ℝ, (s τ → 1 < τ y) ∧ (¬ s τ → τ y < -1) := by
  let w (τ : K →+* ℝ) := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  let v (τ : K →+* ℝ) := (w τ).1
  have hv : Pairwise fun σ τ => ¬ (v σ).IsEquiv (v τ) := by
    intro σ τ hne h
    apply hne
    have he : w σ = w τ := InfinitePlace.eq_iff_isEquiv.mpr h
    apply RingHom.ext
    intro a
    apply Complex.ofReal_injective
    rcases InfinitePlace.mk_eq_iff.mp he with h' | h'
    · exact RingHom.congr_fun h' a
    · simpa only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        Complex.ofRealHom_eq_coe, Complex.conj_ofReal] using RingHom.congr_fun h' a
  have hdense := AbsoluteValue.denseRange_algebraMap_pi (v := v)
    (fun τ => (w τ).isNontrivial) hv
  let z (τ : K →+* ℝ) : K := if s τ then 2 else -2
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp hdense
    (fun τ => WithAbs.toAbs (v τ) (z τ)) 1 zero_lt_one
  refine ⟨y, fun τ => ?_⟩
  have h := (dist_pi_lt_iff zero_lt_one).mp hy τ
  change dist (WithAbs.toAbs (v τ) (z τ)) (WithAbs.toAbs (v τ) y) < 1 at h
  rw [dist_eq_norm, ← WithAbs.toAbs_sub, WithAbs.norm_toAbs_eq] at h
  change ‖(τ (z τ - y) : ℂ)‖ < 1 at h
  rw [Complex.norm_real, Real.norm_eq_abs, map_sub, abs_lt] at h
  constructor
  · intro hs
    simp only [z, if_pos hs, map_ofNat] at h
    linarith
  · intro hs
    simp only [z, if_neg hs, map_neg, map_ofNat] at h
    linarith

lemma lb_approx (K : Type) [Field K] [NumberField K] (d : ℕ) (hd : 1 < d)
    (s : (K →+* ℝ) → Prop) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ x - 1 ∈ Ideal.span {(d : 𝓞 K)} ∧
      ∀ τ : K →+* ℝ, (0 < τ (x : K) ↔ s τ) := by
  rcases isEmpty_or_nonempty (K →+* ℝ) with h | hτ
  · exact ⟨1, one_ne_zero, by simp, fun τ => (h.false τ).elim⟩
  let τ₀ := Classical.choice hτ
  obtain ⟨y, hy⟩ := lb_sign_approx K s
  have ha : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ y)
  obtain ⟨n, z, hne, hnz⟩ := ha.exists_nsmul_eq (𝓞 K)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hne
  have hdn : 1 ≤ (d : ℝ) * (n : ℝ) := by
    exact_mod_cast one_le_mul_of_one_le_of_one_le hd.le hn
  let x : 𝓞 K := 1 + (d : 𝓞 K) * z
  have hx (τ : K →+* ℝ) : τ (x : K) = 1 + (d : ℝ) * (n : ℝ) * τ y := by
    change τ (algebraMap (𝓞 K) K (1 + (d : 𝓞 K) * z)) = _
    simp only [map_add, map_one, map_mul, map_natCast, ← hnz, nsmul_eq_mul, mul_assoc]
  have hsign (τ : K →+* ℝ) : (s τ → 0 < τ (x : K)) ∧ (¬ s τ → τ (x : K) < 0) := by
    rw [hx]
    constructor
    · intro hs
      exact add_pos zero_lt_one
        (mul_pos (zero_lt_one.trans_le hdn) (zero_lt_one.trans ((hy τ).1 hs)))
    · intro hs
      have h := mul_lt_mul_of_pos_left ((hy τ).2 hs) (zero_lt_one.trans_le hdn)
      linarith
  refine ⟨x, ?_, ?_, fun τ => ⟨?_, (hsign τ).1⟩⟩
  · intro he
    have hz : τ₀ (x : K) = 0 := by rw [he, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero]
    by_cases hs : s τ₀
    · exact ((hsign τ₀).1 hs).ne' hz
    · exact ((hsign τ₀).2 hs).ne hz
  · unfold x
    rw [add_sub_cancel_left, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · intro h
    by_contra hs
    exact h.not_ge ((hsign τ).2 hs).le

section RamifiedSigns
open InfinitePlace
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

lemma lb_real (v : LBRam K L) : v.val.IsReal := by
  obtain ⟨w,hw⟩ := comap_surjective (k := K) (K := L) v.val
  have hr := v.property
  change w.comap (algebraMap K L) = v.val at hw
  rw [← hw,isUnramifiedIn_comap,not_isUnramified_iff] at hr
  rw [← hw]
  exact hr.2

def lbReal (v : LBRam K L) : K →+* ℝ := embedding_of_isReal (lb_real K L v)

lemma lb_place (v : LBRam K L) : InfinitePlace.mk (Complex.ofRealHom.comp (lbReal K L v)) = v.val := by
  have he : Complex.ofRealHom.comp (lbReal K L v) = v.val.embedding :=
    RingHom.ext fun x => embedding_of_isReal_apply (lb_real K L v) x
  rw [he,mk_embedding]

lemma lb_real_inj : Function.Injective (lbReal K L) := by
  intro v w h
  apply Subtype.ext
  rw [← lb_place K L v,← lb_place K L w,h]

lemma lb_no_lift (v : LBRam K L) (τ : L →+* ℝ) :
    lbReal K L v ≠ τ.comp (algebraMap K L) := by
  intro h
  have hr : (InfinitePlace.mk (Complex.ofRealHom.comp τ)).IsReal := by
    rw [isReal_mk_iff,ComplexEmbedding.isReal_iff]
    ext x
    simp [ComplexEmbedding.conjugate_coe_eq]
  apply v.property
  rw [← lb_place K L v,h]
  change (InfinitePlace.mk ((Complex.ofRealHom.comp τ).comp (algebraMap K L))).IsUnramifiedIn L
  rw [← comap_mk,isUnramifiedIn_comap,isUnramified_iff]
  exact Or.inl hr

def lbSigns : Kˣ →* (LBRam K L → SignTypeˣ) :=
  MonoidHom.pi fun v =>
    (Units.map (signHom (α := ℝ)).toMonoidHom).comp (Units.map (lbReal K L v).toMonoidHom)

lemma lb_sign_one (x : Kˣ) (v : LBRam K L) :
    lbSigns K L x v = 1 ↔ 0 < lbReal K L v x := by
  rw [← Units.val_inj]
  exact sign_eq_one_iff

lemma lb_sign_card : Nat.card (LBRam K L → SignTypeˣ) = 2 ^ Nat.card (LBRam K L) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun, Nat.card_eq_fintype_card]
  have he : Fintype.card (SignTypeˣ) = 2 := by decide
  rw [he]

lemma lb_sign_ext : ∀ a b : SignTypeˣ, (a = 1 ↔ b = 1) → a = b := by decide

end RamifiedSigns

section Extension
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

def lbExt : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

lemma lb_ext_inj : Function.Injective (lbExt K L) :=
  Units.map_injective (show Function.Injective (algebraMap K L).toMonoidHom from
    (algebraMap K L).injective)

lemma lb_ext_fixed (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (R : Subgroup Lˣ) :
    (R.comap (lbExt K L)).map (lbExt K L) = R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker := by
  rw [Subgroup.map_comap_eq,inf_comm (lbExt K L).range]
  congr 1
  ext x
  rw [lbD_mem]
  constructor
  · rintro ⟨a,rfl⟩
    exact Units.ext (s.commutes (a : K))
  · intro hx
    have hfix (g : L ≃ₐ[K] L) : g (x : L) = x :=
      congrArg Units.val (lb_fixed _ _ s hs x ((lbD_mem _ _ _ _).mpr hx) g)
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (x : L)).mpr hfix)
    have h0 : a ≠ 0 := fun he => (Units.ne_zero x) (ha.symm.trans (by rw [he,map_zero]))
    exact ⟨Units.mk0 a h0,Units.ext ha⟩

lemma lb_ext_mem (R : Subgroup Lˣ) (d : ℕ)
    (hc : lbContains L (Ideal.span {(d : 𝓞 L)}) R)
    (x : Kˣ) (a : 𝓞 K) (ha : (a : K) = x) (hx : a - 1 ∈ Ideal.span {(d : 𝓞 K)})
    (hp : ∀ τ : L →+* ℝ, 0 < τ (algebraMap K L x)) :
    lbExt K L x ∈ R := by
  refine hc _ (algebraMap (𝓞 K) (𝓞 L) a) ?_ ?_ hp
  · change algebraMap K L (a : K) = algebraMap K L (x : K)
    rw [ha]
  · rw [← map_one (algebraMap (𝓞 K) (𝓞 L)),← map_sub]
    have h := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hx
    rwa [Ideal.map_span,Set.image_singleton,map_natCast] at h

end Extension

section Positive
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]

def lbZ (R : Subgroup Lˣ) : Subgroup Lˣ :=
  ((lbSigns K L).ker ⊓ R.comap (lbExt K L)).map (lbExt K L)

lemma lb_z_le (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) (R : Subgroup Lˣ) :
    lbZ K L R ≤ R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker := by
  rw [← lb_ext_fixed K L s hs R]
  exact Subgroup.map_mono inf_le_right

lemma lb_z_mem (R : Subgroup Lˣ) (x : Kˣ) (hx : lbExt K L x ∈ R)
    (h : ∀ v : LBRam K L, 0 < lbReal K L v x) : lbExt K L x ∈ lbZ K L R := by
  refine ⟨x,⟨?_,hx⟩,rfl⟩
  exact funext fun v => (lb_sign_one K L x v).mpr (h _)

lemma lb_z_index (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup Lˣ) (d : ℕ) (hd : 1 < d)
    (hc : lbContains L (Ideal.span {(d : 𝓞 L)}) R) :
    (lbZ K L R).relIndex (R ⊓ (lbD (L ≃ₐ[K] L) Lˣ s).ker) = 2 ^ Nat.card (LBRam K L) := by
  have he : (R.comap (lbExt K L)).map (lbSigns K L) = ⊤ := by
    apply top_unique
    intro t _
    let p (τ : K →+* ℝ) := ∀ v : LBRam K L, lbReal K L v = τ → t v = 1
    obtain ⟨a,ha,hx,hp⟩ := lb_approx K d hd p
    let x := Units.mk0 (a : K) (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
    refine ⟨x,lb_ext_mem K L R d hc x a rfl hx ?_,?_⟩
    · intro τ
      apply (hp (τ.comp (algebraMap K L))).mpr
      exact fun v he' => (lb_no_lift K L v τ he').elim
    · funext v
      apply lb_sign_ext
      rw [lb_sign_one]
      apply (hp _).trans
      exact ⟨fun h => h v rfl,fun h w hw => (congrArg t (lb_real_inj K L hw)).trans h⟩
  rw [← lb_ext_fixed K L s hs R,lbZ,Subgroup.relIndex_map_map_of_injective _ _ (lb_ext_inj K L),
    Subgroup.inf_relIndex_right,Subgroup.relIndex_ker,he,Nat.card_congr Subgroup.topEquiv.toEquiv,
    lb_sign_card]

lemma lb_z_norm (s : L ≃ₐ[K] L) (R : Subgroup Lˣ)
    (hR : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ R, g • x ∈ R) :
    R.map (lbN (L ≃ₐ[K] L) Lˣ) ≤ lbZ K L R := by
  rintro _ ⟨x,hx,rfl⟩
  let a := Units.map (Algebra.norm K (S := L)) x
  have he : lbExt K L a = lbN (L ≃ₐ[K] L) Lˣ x := by
    apply Units.ext
    change _ = (Units.coeHom L) (lbN (L ≃ₐ[K] L) Lˣ x)
    rw [lbN_apply,map_prod]
    exact Algebra.norm_eq_prod_automorphisms K (x : L)
  rw [← he]
  apply lb_z_mem
  · rw [he]
    exact ((lb_stable _ _ s R hR).1 (show lbN _ _ x ∈ R.map (lbN (L ≃ₐ[K] L) Lˣ) from
      ⟨x,hx,rfl⟩)).1
  · intro v
    exact qc_field_norm_pos (x : L) x.ne_zero (lbReal K L v) (fun τ => (lb_no_lift K L v τ).symm)

end Positive

/-! ## A relative normal basis -/

private lemma lb_clear_rat {ι : Type} [Fintype ι] (r : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * r i = z := by
  refine ⟨∏ i, (r i).den, Finset.prod_pos (fun i _ => (r i).den_pos), ?_⟩
  intro i
  let t := ∏ j ∈ Finset.univ.erase i, (r j).den
  refine ⟨(t : ℤ) * (r i).num, ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc,
    Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

private lemma lb_clear_basis {L ι : Type} [Field L] [NumberField L] [Fintype ι]
    (b : Module.Basis ι ℚ L) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z := by
  let r := fun p : ι × Module.Free.ChooseBasisIndex ℤ (𝓞 L) =>
    b.coord p.1 (NumberField.integralBasis L p.2)
  obtain ⟨m, hm, hr⟩ := lb_clear_rat r
  refine ⟨m, hm, ?_⟩
  intro x i
  have hclear (y : L) (hy : y ∈ Submodule.span ℤ (Set.range (NumberField.integralBasis L))) :
      ∃ z : ℤ, (m : ℚ) * b.coord i y = z := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hr (i, j)
    | zero => exact ⟨0, by rw [map_zero, mul_zero, Int.cast_zero]⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨c, hc⟩ := ih'
      exact ⟨a + c, by rw [map_add, mul_add, ha, hc, Int.cast_add]⟩
    | smul a y _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨a * c, by rw [map_zsmul, zsmul_eq_mul, mul_left_comm, hc, Int.cast_mul]⟩
  obtain ⟨z, hz⟩ := hclear x ((NumberField.mem_span_integralBasis L).mpr ⟨x, rfl⟩)
  refine ⟨z, ?_⟩
  change b.coord i ((m : L) * (x : L)) = (z : ℚ)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hz]

lemma qc_normal (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis (ι × (L ≃ₐ[F] L)) ℚ L) (m : ℕ),
      0 < m ∧ (∀ (g : L ≃ₐ[F] L) (i : ι) (j : L ≃ₐ[F] L), g (b (i, j)) = b (i, g * j)) ∧
      (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z := by
  let B := IsGalois.normalBasis F L
  have he (j : L ≃ₐ[F] L) : B j = j (B 1) := IsGalois.normalBasis_apply j
  have hx : IsAlgebraic ℤ (B 1) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (B 1))
  obtain ⟨n, a, hn, ha⟩ := hx.exists_nsmul_eq (𝓞 L)
  have hu : ∀ _j : L ≃ₐ[F] L, IsUnit (n : F) :=
    fun _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  let c := B.isUnitSMul (w := fun _ => (n : F)) hu
  have hc (j : L ≃ₐ[F] L) : c j = j (algebraMap (𝓞 L) L a) := by
    unfold c
    rw [Module.Basis.isUnitSMul_apply, Nat.cast_smul_eq_nsmul, he j, ← map_nsmul, ha]
  let b := (NumberField.integralBasis F).smulTower c
  have hb (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (j : L ≃ₐ[F] L) :
      b (i, j) = algebraMap F L (NumberField.integralBasis F i) * j (algebraMap (𝓞 L) L a) := by
    unfold b
    rw [Module.Basis.smulTower_apply, Algebra.smul_def, hc j]
  obtain ⟨m, hm, hcoord⟩ := lb_clear_basis b
  refine ⟨Module.Free.ChooseBasisIndex ℤ (𝓞 F), inferInstance, b, m, hm, ?_, ?_, hcoord⟩
  · intro g i j
    rw [hb i j, hb i (g * j), map_mul, g.commutes, AlgEquiv.mul_apply]
  · rintro ⟨i, j⟩
    rw [hb i j, NumberField.integralBasis_apply]
    exact (map_isIntegral_int (algebraMap F L)
      (RingOfIntegers.isIntegral_coe (RingOfIntegers.basis F i))).mul
      (map_isIntegral_int j (RingOfIntegers.isIntegral_coe a))

section Grid
variable {L I : Type} [Field L] [NumberField L] [Fintype I]
  (b : Module.Basis I ℚ L) (c : ℕ)

def lbGrid : AddSubgroup L where
  carrier := {x | ∀ i, ∃ z : ℤ, b.coord i x = c * (z : ℚ)}
  zero_mem' i := ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy i
    exact ⟨u+v,by rw [map_add,hu,hv,Int.cast_add,mul_add]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨u,hu⟩ := hx i
    exact ⟨-u,by rw [map_neg,hu,Int.cast_neg,mul_neg]⟩

lemma lb_grid_int (h : ∀ i, IsIntegral ℤ (b i)) {x : L} (hx : x ∈ lbGrid b c) :
    ∃ y : 𝓞 L, x = c * (y : L) := by
  choose z hz using (show ∀ i, ∃ z : ℤ, b.coord i x = c * (z : ℚ) from hx)
  let y : L := ∑ i, z i • b i
  have hy : IsIntegral ℤ y := by
    apply IsIntegral.sum
    intro i _
    rw [zsmul_eq_mul]
    exact (isIntegral_intCast _).mul (h i)
  refine ⟨⟨y,hy⟩,?_⟩
  change x = (c : L) * y
  unfold y
  rw [Finset.mul_sum]
  refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  change b.coord i x • b i = _
  rw [hz, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul, nsmul_eq_mul]

lemma lb_grid_floor (m : ℕ) (hm : ∀ x : 𝓞 L, ∀ i, ∃ z : ℤ, b.repr ((m : L) * x) i = z)
    (y : 𝓞 L) : (c : L) * m * (y : L) ∈ lbGrid b c := by
  intro i
  obtain ⟨z,hz⟩ := hm y i
  refine ⟨z,?_⟩
  rw [mul_assoc,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  exact congrArg ((c : ℚ) * ·) hz

def lbPatch (x : I → L) := ∑ i, b.coord i (x i) • b i

lemma lb_patch_coord (x : I → L) (i : I) : b.coord i (lbPatch b x) = b.coord i (x i) := by
  simp [lbPatch, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

lemma lb_patch_mem (x : I → L) (hx : ∀ i, x i ∈ lbGrid b c) : lbPatch b x ∈ lbGrid b c := by
  intro i
  rw [lb_patch_coord]
  exact hx i i

lemma lb_grid_ext (x y : L) (h : ∀ i, b.coord i x = b.coord i y) : x = y := by
  apply b.repr.injective
  exact Finsupp.ext h

end Grid

section GridAction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {ι : Type} [Fintype ι] (b : Module.Basis (ι × (L ≃ₐ[K] L)) ℚ L)
    (hb : ∀ (g : L ≃ₐ[K] L) (i : ι) (j : L ≃ₐ[K] L), g (b (i,j)) = b (i,g*j))
include hb

lemma lb_grid_action (g : L ≃ₐ[K] L) (i : ι) (j : L ≃ₐ[K] L) (x : L) :
    b.coord (i,g*j) (g x) = b.coord (i,j) x := by
  have he : (b.coord (i,g*j)).comp (g.restrictScalars ℚ).toLinearMap = b.coord (i,j) := by
    apply b.ext
    rintro ⟨a,k⟩
    change b.coord (i,g*j) (g (b (a,k))) = _
    simp only [hb,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      Prod.mk.injEq,mul_right_inj]
  exact DFunLike.congr_fun he x

lemma lb_grid_stable (c : ℕ) (g : L ≃ₐ[K] L) (x : L) (hx : x ∈ lbGrid b c) :
    g x ∈ lbGrid b c := by
  rintro ⟨i,k⟩
  obtain ⟨j,hj⟩ := (Equiv.mulLeft g).surjective k
  change g * j = k at hj
  rw [← hj,lb_grid_action b hb]
  exact hx (i,j)

lemma lb_grid_lift (c n : ℕ) (d : (L ≃ₐ[K] L) → L)
    (hd : ∀ g, d g ∈ lbGrid b c)
    (hc : ∀ g h, ∃ t ∈ lbGrid b c, d g + g (d h) - d (g*h) = (n : L) * t) :
    ∃ w ∈ lbGrid b c, ∀ g, ∃ t ∈ lbGrid b c, d g + g w - w = (n : L) * t := by
  choose t ht he using hc
  let w := lbPatch b fun i => d i.2
  refine ⟨w,lb_patch_mem b c _ (fun i => hd _), ?_⟩
  intro g
  let r := fun i : ι × (L ≃ₐ[K] L) => t g (g⁻¹ * i.2)
  refine ⟨lbPatch b r,lb_patch_mem b c _ (fun i => ht _ _), lb_grid_ext b _ _ ?_⟩
  rintro ⟨i,k⟩
  obtain ⟨j,hj⟩ := (Equiv.mulLeft g).surjective k
  change g * j = k at hj
  rw [← hj]
  have hi := congrArg (b.coord (i,g*j)) (he g j)
  rw [map_sub,map_add,lb_grid_action b hb,← nsmul_eq_mul,map_nsmul] at hi
  unfold w
  rw [map_sub,map_add,lb_grid_action b hb,lb_patch_coord,lb_patch_coord,← nsmul_eq_mul,map_nsmul,
    lb_patch_coord,show r (i,g*j) = t g j by simp [r]]
  exact hi

end GridAction

/-! ## Scaling the lattice and choosing the modulus -/

/-- An integral permutation lattice scaled to make products divisible by the extension degree. -/
structure LBData (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] where
  A : AddSubgroup L
  c : ℕ
  hc : 1 < c
  hd : (NumberField.discr L).natAbs ∣ c
  upper : ∀ x ∈ A, ∃ y : 𝓞 L, x = c * (y : L)
  lower : ∀ y : 𝓞 L, (c : L) ^ 2 * (y : L) ∈ A
  stable : ∀ (g : L ≃ₐ[K] L) x, x ∈ A → g x ∈ A
  prod : ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, x*y = (Nat.card (L ≃ₐ[K] L) : L) * z
  lift : ∀ d : (L ≃ₐ[K] L) → L, (∀ g, d g ∈ A) →
    (∀ g h, ∃ t ∈ A, d g + g (d h) - d (g*h) = (Nat.card (L ≃ₐ[K] L) : L) * t) →
    ∃ w ∈ A, ∀ g, ∃ t ∈ A, d g + g w - w = (Nat.card (L ≃ₐ[K] L) : L) * t

set_option maxHeartbeats 1200000 in
lemma lb_lattice (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : Nonempty (LBData K L) := by
  obtain ⟨ι,fi,b,m,hm,hact,hint,hfloor⟩ := qc_normal K L
  letI : Fintype ι := fi
  let n := Nat.card (L ≃ₐ[K] L)
  let k := (NumberField.discr L).natAbs
  let c := m*n*k*2
  have hn : 0 < n := Nat.card_pos
  have hk : 0 < k := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))
  have h1 : 1 < c := by
    have : 0 < m*n*k := by positivity
    unfold c
    omega
  have hd : k ∣ c := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨lbGrid b c,c,h1,hd,fun _ => lb_grid_int b c hint,?_,
    lb_grid_stable b hact c,?_,lb_grid_lift b hact c n⟩
  · intro y
    have he : (c : L) ^ 2 * (y : L) =
        (c : L) * m * (((n*k*2 : ℕ) : 𝓞 L) * y : 𝓞 L) := by
      unfold c
      simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat]
      ring
    rw [he]
    exact lb_grid_floor b c m hfloor _
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := lb_grid_int b c hint hx
    obtain ⟨v,rfl⟩ := lb_grid_int b c hint hy
    refine ⟨_,lb_grid_floor b c m hfloor (((k*2 : ℕ) : 𝓞 L)*u*v),?_⟩
    change _ = (n : L) * _
    unfold c
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat]
    ring

abbrev LBF (L : Type) [Field L] [NumberField L] (d : ℕ) : Ideal (𝓞 L) :=
  Ideal.span {(d : 𝓞 L)}

lemma lb_mod_ne (L : Type) [Field L] [NumberField L] (d : ℕ) (hd : 1 < d) :
    LBF L d ≠ ⊥ ∧ LBF L d ≠ ⊤ := by
  constructor
  · rw [LBF,Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (by omega)
  · intro he
    have hn : d ∣ (LBF L d).absNorm := by
      rw [LBF,Ideal.absNorm_span_natCast]
      exact dvd_pow_self d (Module.finrank_pos (R := ℤ) (M := 𝓞 L)).ne'
    rw [he,Ideal.absNorm_top] at hn
    exact hd.ne (Nat.eq_one_of_dvd_one hn).symm

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

abbrev level := D.c ^ 2

lemma level_gt : 1 < D.level := one_lt_pow₀ D.hc (by decide)

lemma mul_mem {x y : L} (hx : x ∈ D.A) (hy : y ∈ D.A) : x*y ∈ D.A := by
  obtain ⟨z,hz,he⟩ := D.prod x hx y hy
  rw [he,← nsmul_eq_mul]
  exact D.A.nsmul_mem hz _

def M : Submonoid L where
  carrier := {x | x - 1 ∈ D.A}
  one_mem' := by change (1 : L) - 1 ∈ D.A; rw [sub_self]; exact D.A.zero_mem
  mul_mem' := by
    intro x y hx hy
    change x*y-1 ∈ D.A
    rw [show x*y-1 = (x-1)*(y-1)+(x-1)+(y-1) by ring]
    exact D.A.add_mem (D.A.add_mem (D.mul_mem hx hy) hx) hy

lemma scale {x y : L} (hx : x ∈ D.M) (hy : y ∈ D.A) : x*y ∈ D.A := by
  rw [show x*y = (x-1)*y+y by ring]
  exact D.A.add_mem (D.mul_mem hx hy) hy

lemma diff {x y : L} (hx : x ∈ D.M) (hy : y ∈ D.M) : x-y ∈ D.A := by
  rw [show x-y = (x-1)-(y-1) by ring]
  exact D.A.sub_mem hx hy

lemma actM (g : L ≃ₐ[K] L) (x : L) (hx : x ∈ D.M) : g x ∈ D.M := by
  change g x - 1 ∈ D.A
  rw [← map_one g,← map_sub]
  exact D.stable g _ hx

lemma integralM (x : L) (hx : x ∈ D.M) :
    ∃ y : 𝓞 L, x = (y : L) ∧ IsCoprime (Ideal.span {y}) (LBF L D.level) := by
  obtain ⟨z,hz⟩ := D.upper (x - 1) hx
  refine ⟨1 + z * (D.c : 𝓞 L),?_,?_⟩
  · rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_one,map_natCast]
    exact (sub_eq_iff_eq_add'.mp hz).trans (by rw [mul_comm])
  · rw [LBF,Ideal.isCoprime_span_singleton_iff,level,Nat.cast_pow]
    exact (isCoprime_one_left.add_mul_right_left z).pow_right

lemma nonzero (x : L) (hx : x ∈ D.M) : x ≠ 0 := by
  obtain ⟨y,rfl,hy⟩ := D.integralM x hx
  intro he
  rw [RingOfIntegers.coe_eq_zero_iff] at he
  rw [he,Ideal.span_singleton_eq_bot.mpr rfl,← Ideal.zero_eq_bot] at hy
  exact (lb_mod_ne L D.level D.level_gt).2 (Ideal.isUnit_iff.mp (isCoprime_zero_left.mp hy))

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

def R : Subgroup Lˣ where
  carrier := {x | ∃ a ∈ D.M, a * (x : L) ∈ D.M}
  one_mem' := ⟨1,D.M.one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha,hax⟩ ⟨b,hb,hby⟩
    refine ⟨a*b,D.M.mul_mem ha hb,?_⟩
    rw [Units.val_mul,mul_mul_mul_comm]
    exact D.M.mul_mem hax hby
  inv_mem' := by
    rintro x ⟨a,ha,hax⟩
    refine ⟨a * (x : L),hax,?_⟩
    rwa [mul_assoc,Units.mul_inv,mul_one]

lemma actR (g : L ≃ₐ[K] L) : ∀ x ∈ D.R, g • x ∈ D.R := by
  rintro x ⟨a,ha,hx⟩
  refine ⟨g a,D.actM g a ha,?_⟩
  change g a * g (x : L) ∈ D.M
  rw [← map_mul]
  exact D.actM g _ hx

lemma memR (x : Lˣ) (hx : (x : L) ∈ D.M) : x ∈ D.R := ⟨1,D.M.one_mem,by rwa [one_mul]⟩

lemma contains' (x : Lˣ) (a : 𝓞 L) (ha : (a : L) = x)
    (hx : a - 1 ∈ LBF L D.level) : x ∈ D.R := by
  refine D.memR x ?_
  rw [LBF,Ideal.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  change (x : L)-1 ∈ D.A
  rw [← ha,RingOfIntegers.coe_eq_algebraMap,← map_one (algebraMap (𝓞 L) L),
    ← map_sub,hb,map_mul,map_natCast,level,Nat.cast_pow]
  exact D.lower b

lemma contains : lbContains L (LBF L D.level) D.R := fun x a ha hx _ => D.contains' x a ha hx

end LBData

/-! ## A multiplicative cocycle in the ray subgroup -/

private lemma lb_den_prod {ι L : Type} [Fintype ι] [Field L] (M : Submonoid L)
    (f : ι → L) (hf : ∀ i, f i ∈ M) (i : ι) (x : L) (hx : f i * x ∈ M) :
    (∏ j, f j) * x ∈ M := by
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i), mul_assoc]
  exact M.mul_mem (M.prod_mem fun j _ => hf j) hx

lemma lb_den (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (M : Submonoid L)
    (hM : ∀ (g : L ≃ₐ[K] L), ∀ x ∈ M, g x ∈ M) (h0 : ∀ x ∈ M, x ≠ 0)
    (u : (L ≃ₐ[K] L) → Lˣ) (hu : ∀ g, ∃ v ∈ M, v * (u g : L) ∈ M) :
    ∃ a ∈ M, (∀ g : L ≃ₐ[K] L, g a = a) ∧ (∀ τ : L →+* ℝ, 0 < τ a) ∧
      ∀ g, a * (u g : L) ∈ M := by
  choose v hv using hu
  let b := ∏ g, v g
  have hb : b ∈ M := M.prod_mem fun g _ => (hv g).1
  let c := ∏ σ : L ≃ₐ[K] L, σ b
  have hc : c ∈ M := M.prod_mem fun σ _ => hM σ b hb
  refine ⟨c ^ 2, M.pow_mem hc 2, ?_, ?_, ?_⟩
  · intro g
    have hgc : g c = c := by
      unfold c
      rw [map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    rw [map_pow, hgc]
  · intro τ
    rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero τ).mpr (h0 c hc))
  · intro g
    rw [sq, mul_assoc]
    refine M.mul_mem hc ?_
    have hb' : b * (u g : L) ∈ M :=
      lb_den_prod M v (fun j => (hv j).1) g _ (hv g).2
    exact lb_den_prod M (fun σ : L ≃ₐ[K] L => σ b) (fun σ => hM σ b hb) 1 _ hb'

lemma lb_average (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (A : AddSubgroup L) (u : (L ≃ₐ[K] L) → Lˣ)
    (hu : ∀ g h, (u (g * h) : L) = (u g : L) * g (u h : L))
    (y : L) (hy : y - 1 ∈ A)
    (hc : ∀ g, ∃ b ∈ A, (u g : L) * g y - y = (Nat.card (L ≃ₐ[K] L) : L) * b) :
    ∃ z : L, z - 1 ∈ A ∧ ∀ g, (u g : L) * g z = z := by
  let n := Nat.card (L ≃ₐ[K] L)
  let t := fun g : L ≃ₐ[K] L => (u g : L) * g y
  have hn : 0 < n := Nat.card_pos
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  choose b hb he using hc
  have havg : (∑ g, t g) / (n : L) = y + ∑ g, b g := by
    apply (div_eq_iff hnL).mpr
    calc
      (∑ g, t g) = ∑ g, (y + (n : L) * b g) :=
        Finset.sum_congr rfl fun g _ => sub_eq_iff_eq_add'.mp (he g)
      _ = (y + ∑ g, b g) * (n : L) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          show Fintype.card (L ≃ₐ[K] L) = n from Fintype.card_eq_nat_card,
          nsmul_eq_mul, ← Finset.mul_sum, ← mul_add, mul_comm]
  refine ⟨(∑ g, t g) / (n : L), ?_, ?_⟩
  · rw [havg, add_sub_right_comm]
    exact A.add_mem hy (A.sum_mem fun g _ => hb g)
  · intro g
    rw [map_div₀, map_natCast, map_sum, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.mulLeft g) t)
    intro h _
    change (u g : L) * g ((u h : L) * h y) = (u (g * h) : L) * (g * h) y
    rw [hu, AlgEquiv.mul_apply, map_mul, mul_assoc]

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

/- First correct the additive cocycle modulo the degree. Multiplication by a
second common denominator keeps every term in the integral lattice. -/
set_option maxHeartbeats 1200000 in
lemma correct (u : (L ≃ₐ[K] L) → Lˣ)
    (hu : ∀ g h, (u (g*h) : L) = (u g : L) * g (u h : L))
    (a : L) (ha : a ∈ D.M) (hf : ∀ g : L ≃ₐ[K] L, g a = a)
    (hm : ∀ g, a * (u g : L) ∈ D.M) :
    ∃ b ∈ D.A, ∀ g, ∃ t ∈ D.A,
      a^2 * ((u g : L) - 1) + g b - b = (Nat.card (L ≃ₐ[K] L) : L) * t := by
  let d := fun g => a^2 * ((u g : L) - 1)
  have h (g) : a * ((u g : L) - 1) ∈ D.A := by
    rw [mul_sub,mul_one]
    exact D.diff (hm g) ha
  have hd (g) : d g ∈ D.A := by
    unfold d
    rw [sq,mul_assoc]
    exact D.scale ha (h g)
  refine D.lift d hd ?_
  intro g k
  obtain ⟨t,ht,he⟩ := D.prod _ (h g) _ (D.stable g _ (h k))
  refine ⟨-t,D.A.neg_mem ht,?_⟩
  rw [mul_neg,← he]
  unfold d
  rw [hu,map_mul,map_pow,hf,map_mul,hf,map_sub,map_one]
  ring

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

set_option maxHeartbeats 1500000 in
lemma solve (u : (L ≃ₐ[K] L) → Lˣ) (hr : ∀ g, u g ∈ D.R)
    (hu : ∀ g h, (u (g*h) : L) = (u g : L) * g (u h : L)) :
    ∃ z ∈ D.M, ∀ g, (u g : L) * g z = z := by
  obtain ⟨a,ha,hf,_,hm⟩ := lb_den K L D.M D.actM D.nonzero u hr
  obtain ⟨b,hb,hc⟩ := D.correct u hu a ha hf hm
  let y := a * (a^2 + b)
  have hy : y ∈ D.M := by
    apply D.M.mul_mem ha
    change a^2 + b - 1 ∈ D.A
    rw [add_sub_right_comm]
    exact D.A.add_mem (D.M.pow_mem ha 2) hb
  refine lb_average K L D.A u hu y hy ?_
  intro g
  obtain ⟨t,ht,he⟩ := hc g
  obtain ⟨v,hv,hev⟩ := D.prod _ (D.diff (hm g) ha) _ (D.stable g _ hb)
  refine ⟨a*t + v,D.A.add_mem (D.scale ha ht) hv,?_⟩
  rw [mul_add,mul_left_comm _ a t,← he,← hev]
  unfold y
  simp only [map_mul,map_add,map_pow,hf]
  ring

end LBData

lemma lb_cyclic_cocycle (G X : Type) [Group G] [Fintype G] [CommGroup X]
    [MulDistribMulAction G X] (s : G) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (R : Subgroup X) (hR : ∀ g : G, ∀ x ∈ R, g • x ∈ R)
    (x : X) (hx : x ∈ R) (hn : lbN G X x = 1) :
    ∃ u : G → X, (∀ g, u g ∈ R) ∧ (∀ g h, u (g*h) = u g * g • u h) ∧ u s = x := by
  let f (k : ℕ) := ∏ i ∈ Finset.range k, (s ^ i) • x
  have hadd (a b : ℕ) : f (a + b) = f a * (s ^ a) • f b := by
    simp only [f, Finset.prod_range_add, Finset.smul_prod', pow_add, mul_smul]
  -- A full period contains every element of G exactly once.
  have hcycle : f (orderOf s) = 1 := by
    refine Eq.trans ?_ hn
    rw [lbN_apply]
    unfold f
    refine Finset.prod_bij (fun i _ => s ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro i hi j hj hij
      exact pow_injOn_Iio_orderOf (x := s) (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · intro g _
      obtain ⟨i, rfl⟩ := hs g
      exact ⟨i % orderOf s, Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos s)),
        pow_mod_orderOf s i⟩
  have hper : Function.Periodic f (orderOf s) := by
    intro k
    rw [hadd, hcycle, MulDistribMulAction.smul_one, mul_one]
  have hmod (k : ℕ) : f (k % orderOf s) = f k := by
    have hk : f (k % orderOf s + (k / orderOf s) * orderOf s) = f (k % orderOf s) :=
      hper.nat_mul (k / orderOf s) (k % orderOf s)
    rw [Nat.mul_comm, Nat.mod_add_div] at hk
    exact hk.symm
  let u (g : G) := f (hs g).choose
  have hu (n : ℕ) : u (s ^ n) = f n := by
    unfold u
    rw [← hmod (hs (s ^ n)).choose, pow_inj_mod.mp (hs (s ^ n)).choose_spec, hmod]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro g
    unfold u f
    exact R.prod_mem (fun i _ => hR (s ^ i) x hx)
  · intro g h
    obtain ⟨i, rfl⟩ := hs g
    obtain ⟨j, rfl⟩ := hs h
    rw [← pow_add, hu (i + j), hu i, hu j, hadd]
  · simpa only [pow_one, f, Finset.prod_range_one, pow_zero, one_smul] using hu 1

lemma lb_hilbert {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L) (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.R.map (lbD (L ≃ₐ[K] L) Lˣ s) = D.R ⊓ (lbN (L ≃ₐ[K] L) Lˣ).ker := by
  refine le_antisymm (lb_stable _ _ s _ D.actR).2 ?_
  intro x hx
  obtain ⟨u,hr,hu,he⟩ := lb_cyclic_cocycle _ Lˣ s hs D.R D.actR x⁻¹
    (D.R.inv_mem hx.1) ((lbN (L ≃ₐ[K] L) Lˣ).ker.inv_mem hx.2)
  obtain ⟨z,hz,hg⟩ := D.solve u hr fun g h => congrArg Units.val (hu g h)
  let y := Units.mk0 z (D.nonzero z hz)
  refine ⟨y,D.memR y hz,?_⟩
  rw [lbD_apply,div_eq_iff_eq_mul]
  have h : x⁻¹ * (s • y) = y := by
    apply Units.ext
    rw [← he]
    exact hg s
  exact inv_mul_eq_iff_eq_mul.mp h

/-! ## Finiteness of ray classes -/

def rayM {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Submonoid (Ideal (𝓞 K)) where
  carrier := {J | IsCoprime J f}
  one_mem' := isCoprime_one_left
  mul_mem' := by
    intro I J hI hJ
    exact IsCoprime.mul_left hI hJ

def rayP {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  α ≠ 0 ∧ α - 1 ∈ f ∧ ∀ τ : K →+* ℝ, 0 < τ (α : K)

private lemma rayP_one {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    rayP f 1 := by
  refine ⟨one_ne_zero, by rw [sub_self]; exact f.zero_mem, ?_⟩
  intro τ
  change 0 < τ 1
  rw [map_one]
  exact zero_lt_one

private lemma rayP_mul {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    {α β : 𝓞 K} (hα : rayP f α) (hβ : rayP f β) : rayP f (α * β) := by
  refine ⟨mul_ne_zero hα.1 hβ.1, ?_, ?_⟩
  · rw [show α * β - 1 = α * (β - 1) + (α - 1) by ring]
    exact f.add_mem (f.mul_mem_left α hβ.2.1) hα.2.1
  · intro τ
    change 0 < τ ((α : K) * (β : K))
    rw [map_mul]
    exact mul_pos (hα.2.2 τ) (hβ.2.2 τ)

def rayC {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    Con (rayM f) where
  r I J := ∃ α β : 𝓞 K, rayP f α ∧ rayP f β ∧
    Ideal.span {α} * I.1 = Ideal.span {β} * J.1
  iseqv := by
    constructor
    · intro I
      exact ⟨1, 1, rayP_one f, rayP_one f, rfl⟩
    · rintro I J ⟨α, β, hα, hβ, h⟩
      exact ⟨β, α, hβ, hα, h.symm⟩
    · rintro I J L ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
      refine ⟨γ * α, β * δ, rayP_mul hγ hα, rayP_mul hβ hδ, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_mul_span_singleton, mul_assoc, h, mul_left_comm, g, mul_assoc]
  mul' := by
    rintro I J U V ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, g⟩
    refine ⟨α * γ, β * δ, rayP_mul hα hγ, rayP_mul hβ hδ, ?_⟩
    change Ideal.span {α * γ} * (I.1 * U.1) = Ideal.span {β * δ} * (J.1 * V.1)
    rw [← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm, h, g, mul_mul_mul_comm]

-- Translation by an ideal class is injective by cancellation of the common
-- nonzero ideal. Finiteness then puts the identity in the image.
lemma ray_group {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}
    (hf : f ≠ ⊤) [Finite (rayC f).Quotient] :
    ∀ x : (rayC f).Quotient, IsUnit x := by
  intro x
  refine Con.induction_on x ?_
  intro I
  have hI : I.1 ≠ 0 := by
    intro hz
    have hc : IsCoprime I.1 f := I.2
    apply hf
    simpa only [hz, Ideal.zero_eq_bot, bot_sup_eq] using hc.sup_eq
  have hinj : Function.Injective (fun y : (rayC f).Quotient => (I : (rayC f).Quotient) * y) := by
    intro y z
    refine Con.induction_on₂ y z ?_
    intro J L he
    change ((I * J : rayM f) : (rayC f).Quotient) =
      ((I * L : rayM f) : (rayC f).Quotient) at he
    obtain ⟨α, β, hα, hβ, h⟩ := (rayC f).eq.mp he
    apply (rayC f).eq.mpr
    refine ⟨α, β, hα, hβ, ?_⟩
    change Ideal.span {α} * (I.1 * J.1) = Ideal.span {β} * (I.1 * L.1) at h
    rw [mul_left_comm, mul_left_comm (Ideal.span {β})] at h
    exact mul_left_cancel₀ hI h
  exact isUnit_iff_exists_inv.mpr (Finite.surjective_of_injective hinj 1)

section RayFinite
variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_nn (hf : f ≠ ⊤) (I : rayM f) : I.1 ≠ 0 := by
  intro h
  have hi : IsCoprime I.1 f := I.2
  apply hf
  simpa only [h, Ideal.zero_eq_bot, bot_sup_eq] using hi.sup_eq

private def ray_c (hf : f ≠ ⊤) : rayM f →* ClassGroup (𝓞 K) :=
  ClassGroup.mk0.comp ({
    toFun := fun I => ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl } : rayM f →* (Ideal (𝓞 K))⁰)

private lemma ray_pair (hf : f ≠ ⊤) :
    ∃ B : ClassGroup (𝓞 K) → rayM f, ∀ I : rayM f,
      ∃ x : 𝓞 K, x ≠ 0 ∧ I.1 * (B (ray_c hf I)).1 = Ideal.span {x} := by
  let c := ray_c hf
  let B : ClassGroup (𝓞 K) → rayM f := fun t =>
    if h : ∃ J, t = (c J)⁻¹ then h.choose else 1
  refine ⟨B,fun I => ?_⟩
  have he : ∃ J, c I = (c J)⁻¹ := by
    let n := Nat.card (ClassGroup (𝓞 K))
    have hn : 0 < n := Nat.card_pos
    refine ⟨(I : rayM f) ^ (n-1), ?_⟩
    rw [map_pow,eq_inv_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel hn]
    exact pow_card_eq_one'
  have hval : c I = (c (B (c I)))⁻¹ := by
    dsimp only [B]
    rw [dif_pos he]
    exact he.choose_spec
  exact (ClassGroup.mk0_eq_mk0_inv_iff
    (I := ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩)
    (J := ⟨(B (c I)).1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf _)⟩)).mp hval

private lemma ray_inv_res (hf : f ≠ ⊤) (x : 𝓞 K)
    (hc : IsCoprime (Ideal.span {x}) f) :
    ∃ z : 𝓞 K, z ≠ 0 ∧ Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
  have h : (1 : 𝓞 K) ∈ Ideal.span {x} ⊔ f := by rw [hc.sup_eq];trivial
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hu
  have hz : Ideal.Quotient.mk f x * Ideal.Quotient.mk f z = 1 := by
    have hh := congrArg (Ideal.Quotient.mk f) he
    rwa [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hv,add_zero,map_one] at hh
  refine ⟨z,?_,hz⟩
  intro he'
  rw [he',map_zero,mul_zero] at hz
  exact hf (f.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk f 1 = 0 by rw [map_one,← hz])))

private lemma ray_residues (hf : f ≠ ⊤) (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime (Ideal.span {x}) f)
    (hxy : Ideal.Quotient.mk f x = Ideal.Quotient.mk f y)
    (hsgn : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (y : K)) :
    ∃ t : 𝓞 K, rayP f (t*x) ∧ rayP f (t*y) := by
  obtain ⟨z,hz,hxz⟩ := ray_inv_res hf x hc
  let t := x*z^2
  have ht : t ≠ 0 := mul_ne_zero hx (pow_ne_zero 2 hz)
  have hres : Ideal.Quotient.mk f t * Ideal.Quotient.mk f x = 1 := by
    rw [show t = x*z^2 from rfl, map_mul,map_pow,
      show Ideal.Quotient.mk f x * Ideal.Quotient.mk f z ^ 2 * Ideal.Quotient.mk f x =
        (Ideal.Quotient.mk f x * Ideal.Quotient.mk f z)^2 by ring,hxz,one_pow]
  have hpos (v : 𝓞 K) (hv : v ≠ 0) (he : ∀ τ : K →+* ℝ, 0 < τ (x : K) ↔ 0 < τ (v : K)) :
      ∀ τ : K →+* ℝ, 0 < τ ((t * v : 𝓞 K) : K) := by
    intro τ
    have nz (w : 𝓞 K) (hw : w ≠ 0) : τ (w : K) ≠ 0 := by
      intro h
      exact hw (RingOfIntegers.ext (τ.injective (h.trans (map_zero τ).symm)))
    change 0 < τ (((x : K)*(z : K)^2)*(v : K))
    rw [map_mul,map_mul,map_pow,mul_right_comm]
    refine mul_pos ?_ (sq_pos_of_ne_zero (nz z hz))
    rcases lt_or_gt_of_ne (nz x hx) with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt
        (mt (he τ).mpr (not_lt.mpr h.le))) (nz v hv))
    · exact mul_pos h ((he τ).mp h)
  refine ⟨t,⟨mul_ne_zero ht hx,?_,hpos x hx (fun _ => Iff.rfl)⟩,
    mul_ne_zero ht hy,?_,hpos y hy hsgn⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,hres,map_one,sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,← hxy,hres,map_one,sub_self]

end RayFinite

section RayInj

variable {K : Type} [Field K] [NumberField K] {f : Ideal (𝓞 K)}

private lemma ray_finite (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) : Finite (rayC f).Quotient := by
  letI : Finite (𝓞 K ⧸ f) := (Ideal.absNorm_ne_zero_iff f).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hf0)
  obtain ⟨B,hB⟩ := ray_pair hf
  choose x hx he using hB
  let c := ray_c hf
  let tag : rayM f → ClassGroup (𝓞 K) × (𝓞 K ⧸ f) × ((K →+* ℝ) → Bool) :=
    fun I => (c I,Ideal.Quotient.mk f (x I),fun τ => decide (0 < τ (x I : K)))
  have heq (I J : rayM f) (h : tag I = tag J) :
      (I : (rayC f).Quotient) = (J : (rayC f).Quotient) := by
    obtain ⟨hc,hx',hs⟩ := show c I = c J ∧
        Ideal.Quotient.mk f (x I) = Ideal.Quotient.mk f (x J) ∧
        (fun τ : K →+* ℝ => decide (0 < τ (x I : K))) =
        (fun τ : K →+* ℝ => decide (0 < τ (x J : K))) from by
      simpa only [tag,Prod.mk.injEq] using h
    have hsign (τ : K →+* ℝ) : 0 < τ (x I : K) ↔ 0 < τ (x J : K) := by
      simpa only [decide_eq_decide] using congrFun hs τ
    have hm : IsCoprime (Ideal.span {x I}) f := by
      rw [← he I]
      exact (show IsCoprime I.1 f from I.2).mul_left (B (c I)).2
    obtain ⟨t,ht,ht'⟩ := ray_residues hf _ _ (hx I) (hx J) hm hx' hsign
    apply (rayC f).eq.mpr
    refine ⟨t*x J,t*x I,ht',ht,?_⟩
    change Ideal.span {t*x J} * I.1 = Ideal.span {t*x I} * J.1
    rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      ← he I,← he J]
    change Ideal.span {t} * (J.1 * (B (c J)).1) * I.1 =
      Ideal.span {t} * (I.1 * (B (c I)).1) * J.1
    rw [hc]
    ac_rfl
  choose rep hrep using (show ∀ z : (rayC f).Quotient,
      ∃ I : rayM f, (I : (rayC f).Quotient) = z from fun z =>
        Con.induction_on z (fun I => ⟨I,rfl⟩))
  apply Finite.of_injective (fun z => tag (rep z))
  intro y z h
  exact (hrep y).symm.trans ((heq (rep y) (rep z) h).trans (hrep z))

end RayInj

/-! ## Fractional ideals prime to the modulus -/

section FractionGroup
variable {S X Y : Type} [CommMonoid S] [CommGroup X] [CommGroup Y]

def lbFrac (f : S →* X) : Subgroup X where
  carrier := {x | ∃ i j, x = f i / f j}
  one_mem' := ⟨1,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i*k,j*l,by rw [map_mul,map_mul,div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨j,i,inv_div _ _⟩

lemma lb_frac_mem (f : S →* X) (i : S) : f i ∈ lbFrac f :=
  ⟨i,1,by simp⟩

lemma lb_frac_finite (f : S →* X) (q : X →* Y) (c : Con S)
    [Finite c.Quotient] (h : ∀ i j : S, c i j → q (f i) = q (f j)) :
    Finite ((lbFrac f).map q) := by
  choose r hr using (show ∀ z : c.Quotient, ∃ i : S, (i : c.Quotient) = z from fun z =>
    Con.induction_on z (fun i => ⟨i,rfl⟩))
  let p : c.Quotient × c.Quotient → (lbFrac f).map q := fun z =>
    ⟨q (f (r z.1) / f (r z.2)),⟨_,⟨_,_,rfl⟩,rfl⟩⟩
  apply Finite.of_surjective p
  rintro ⟨_,_,⟨i,j,rfl⟩,rfl⟩
  refine ⟨(i,j),Subtype.ext ?_⟩
  change q (f (r i) / f (r j)) = q (f i / f j)
  rw [map_div,map_div,h _ _ (c.eq.mp (hr i)),h _ _ (c.eq.mp (hr j))]

lemma lb_frac_index (f : S →* X) (R : Subgroup X) (c : Con S) [Finite c.Quotient]
    (h : ∀ {Y : Type} [CommGroup Y], ∀ q : X →* Y, R ≤ q.ker →
      ∀ i j : S, c i j → q (f i) = q (f j)) :
    R.relIndex (lbFrac f) ≠ 0 := by
  let q := QuotientGroup.mk' R
  have hq : q.ker = R := QuotientGroup.ker_mk' _
  haveI := lb_frac_finite f q c (h q hq.ge)
  rw [← hq,Subgroup.relIndex_ker]
  exact Nat.card_pos.ne'

end FractionGroup

section IntegralIdeals
variable {L : Type} [Field L] [NumberField L] {f : Ideal (𝓞 L)}

def lbI (hf : f ≠ ⊤) : rayM f →* LBJ L :=
  (FractionalIdeal.mk0 L).comp ({
    toFun := fun I => ⟨I.1,mem_nonZeroDivisors_iff_ne_zero.mpr (ray_nn hf I)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl } : rayM f →* (Ideal (𝓞 L))⁰)

lemma lb_I_coe (hf : f ≠ ⊤) (I : rayM f) :
    ((lbI hf I : LBJ L) : FractionalIdeal (𝓞 L)⁰ L) = ↑I.1 := rfl

lemma lb_I_inj (hf : f ≠ ⊤) : Function.Injective (lbI hf) := by
  intro i j h
  exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K := L) (congrArg Units.val h))

lemma lb_I_span (hf : f ≠ ⊤) (a : 𝓞 L) (hc : IsCoprime (Ideal.span {a}) f)
    (x : Lˣ) (hx : (a : L) = x) :
    lbI hf ⟨Ideal.span {a},hc⟩ = lbP L x := by
  apply Units.ext
  rw [lb_I_coe,lbP,coe_toPrincipalIdeal,← hx]
  exact FractionalIdeal.coeIdeal_span_singleton _

end IntegralIdeals

section Principal
variable {L : Type} [Field L] [NumberField L] {f : Ideal (𝓞 L)}

lemma lb_ray_eq {B : Type} [CommGroup B] (hf : f ≠ ⊤) (q : LBJ L →* B)
    (R : Subgroup Lˣ) (hc : lbContains L f R) (hq : R.map (lbP L) ≤ q.ker)
    (I J : rayM f) (he : rayC f I J) : q (lbI hf I) = q (lbI hf J) := by
  obtain ⟨a,b,ha,hb,h⟩ := he
  let u (x : 𝓞 L) (hx : rayP f x) :=
    Units.mk0 (x : L) (RingOfIntegers.coe_eq_zero_iff.not.mpr hx.1)
  have hp (x : 𝓞 L) (hx : rayP f x) : q (lbP L (u x hx)) = 1 :=
    hq ⟨u x hx,hc _ x rfl hx.2.1 hx.2.2,rfl⟩
  have heq (x : 𝓞 L) (hx : rayP f x) :
      (lbP L (u x hx) : FractionalIdeal (𝓞 L)⁰ L) = ↑(Ideal.span {x}) := by
    rw [lbP,coe_toPrincipalIdeal,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hmm : lbP L (u a ha) * lbI hf I = lbP L (u b hb) * lbI hf J := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,lb_I_coe,lb_I_coe,heq a ha,heq b hb,
      ← FractionalIdeal.coeIdeal_mul,← FractionalIdeal.coeIdeal_mul,h]
  have ht := congrArg q hmm
  rwa [map_mul,map_mul,hp a ha,hp b hb,one_mul,one_mul] at ht

set_option maxHeartbeats 1200000 in
lemma lb_ray_index (hf0 : f ≠ ⊥) (hf : f ≠ ⊤) (R : Subgroup Lˣ) (hc : lbContains L f R) :
    (R.map (lbP L)).relIndex (lbFrac (lbI hf)) ≠ 0 := by
  haveI : Finite (rayC f).Quotient := ray_finite hf0 hf
  exact lb_frac_index (lbI hf) _ (rayC f) fun q hq => lb_ray_eq hf q R hc hq

end Principal

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (D : LBData K L)

abbrev proper (F : Type) [Field F] [NumberField F] : LBF F D.level ≠ ⊤ :=
  (lb_mod_ne F D.level D.level_gt).2

abbrev J := lbFrac (lbI (D.proper L))

lemma principalM (x : Lˣ) (hx : (x : L) ∈ D.M) : lbP L x ∈ D.J := by
  obtain ⟨y,hy,hc⟩ := D.integralM _ hx
  rw [← lb_I_span (D.proper L) y hc x hy.symm]
  exact lb_frac_mem _ _

lemma principalR : D.R.map (lbP L) ≤ D.J := by
  rintro _ ⟨x,⟨a,ha,hax⟩,rfl⟩
  let z := Units.mk0 a (D.nonzero a ha)
  have h : lbP L z * lbP L x ∈ D.J := by
    rw [← map_mul]
    exact D.principalM (z*x) hax
  exact (D.J.mul_mem_cancel_left (D.principalM z ha)).mp h

lemma ray_index : (D.R.map (lbP L)).relIndex D.J ≠ 0 :=
  lb_ray_index (lb_mod_ne L D.level D.level_gt).1 (D.proper L) D.R D.contains

end LBData

/-! ## Galois action and descent of ideals -/

section FractionalMaps
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev lbIE (g : L ≃ₐ[K] L) : 𝓞 L ≃+* 𝓞 L :=
  RingOfIntegers.mapRingEquiv g.toRingEquiv

abbrev lbFE (g : L ≃ₐ[K] L) : FractionalIdeal (𝓞 L)⁰ L ≃+* FractionalIdeal (𝓞 L)⁰ L :=
  FractionalIdeal.ringEquivOfRingEquiv L L (lbIE g)

def lbJE (g : L ≃ₐ[K] L) : LBJ L ≃* LBJ L :=
  Units.mapEquiv (lbFE g).toMulEquiv

end FractionalMaps

local instance lbJAction {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : MulDistribMulAction (L ≃ₐ[K] L) (LBJ L) where
  smul g x := lbJE g x
  one_smul x := by
    apply Units.ext
    change FractionalIdeal.ringEquivOfRingEquiv L L (RingEquiv.refl (𝓞 L)) x = _
    rw [FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  mul_smul g h x := Units.ext
    (FractionalIdeal.ringEquivOfRingEquiv_trans_apply L L L (lbIE h) (lbIE g) x)
  smul_one g := map_one (lbJE g)
  smul_mul g x y := map_mul (lbJE g) x y

section FractionalAction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma lb_smul_J (g : L ≃ₐ[K] L) (x : LBJ L) :
    ((g • x : LBJ L) : FractionalIdeal (𝓞 L)⁰ L) = lbFE g x := rfl

lemma lb_IE_map (g : L ≃ₐ[K] L) (x : L) :
    IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (lbIE g) x = g x := by
  have he : (IsFractionRing.ringEquivOfRingEquiv (K := L) (L := L) (lbIE g) : L →+* L) =
      (g : L →+* L) := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 L)
    intro a
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a
  exact DFunLike.congr_fun he x

lemma lb_smul_P (g : L ≃ₐ[K] L) (x : Lˣ) : g • lbP L x = lbP L (g • x) := by
  apply Units.ext
  rw [lb_smul_J,lbP,coe_toPrincipalIdeal,coe_toPrincipalIdeal,lbFE,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,lb_IE_map]
  rfl

end FractionalAction

open scoped Pointwise in
lemma lb_FE_ideal {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (g : L ≃ₐ[K] L) (I : Ideal (𝓞 L)) :
    lbFE g I = (↑(g • I) : FractionalIdeal (𝓞 L)⁰ L) := by
  haveI := RingHomInvPair.of_ringEquiv (lbIE g)
  haveI := RingHomInvPair.of_ringEquiv_symm (lbIE g)
  ext x
  rw [lbFE,FractionalIdeal.ringEquivOfRingEquiv_apply,FractionalIdeal.mem_coeIdeal]
  change x ∈ Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv L L (lbIE g)).toLinearMap
    (↑(I : FractionalIdeal (𝓞 L)⁰ L)) ↔ ∃ a ∈ I.map (lbIE g), algebraMap (𝓞 L) L a = x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hy
    refine ⟨lbIE g a,Ideal.mem_map_of_mem _ ha,?_⟩
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a).symm
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective (lbIE g) (lbIE g).surjective).mp hz
    refine ⟨algebraMap (𝓞 L) L a,FractionalIdeal.mem_coeIdeal_of_mem _ ha,?_⟩
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := L) (L := L) (lbIE g) a

section MovingIdeals
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma lb_map_coprime {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (d : ℕ) (I : Ideal A) (h : IsCoprime I (Ideal.span {(d : A)})) :
    IsCoprime (I.map f) (Ideal.span {(d : B)}) := by
  have he := congrArg (Ideal.map f) h.sup_eq
  rw [Ideal.map_sup,Ideal.map_top,Ideal.map_span,Set.image_singleton,map_natCast] at he
  exact Ideal.isCoprime_iff_sup_eq.mpr he

abbrev lbRay (K : Type) [Field K] [NumberField K] (d : ℕ) := rayM (LBF K d)

variable {d : ℕ}
def lbMove (g : L ≃ₐ[K] L) (I : lbRay L d) : lbRay L d :=
  ⟨g • I.1,lb_map_coprime (lbIE g : 𝓞 L →+* 𝓞 L) d I.1 I.2⟩

lemma lb_move (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) (I : lbRay L d) :
    g • lbI hf I = lbI hf (lbMove g I) := by
  apply Units.ext
  rw [lb_smul_J,lb_I_coe,lb_I_coe,lb_FE_ideal]
  rfl

lemma lb_actJ (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) :
    ∀ x ∈ lbFrac (lbI hf), g • x ∈ lbFrac (lbI hf) := by
  rintro _ ⟨i,j,rfl⟩
  exact ⟨lbMove g i,lbMove g j,by rw [smul_div',lb_move,lb_move]⟩

def lbUp (L : Type) [Field L] [NumberField L] [Algebra K L] (d : ℕ) :
    lbRay K d →* lbRay L d where
  toFun I := ⟨I.1.map (algebraMap (𝓞 K) (𝓞 L)),
    lb_map_coprime (algebraMap (𝓞 K) (𝓞 L)) d I.1 I.2⟩
  map_one' := by
    apply Subtype.ext
    change Ideal.map (algebraMap (𝓞 K) (𝓞 L)) 1 = 1
    simp only [Ideal.one_eq_top,Ideal.map_top]
  map_mul' I J := Subtype.ext (Ideal.map_mul (algebraMap (𝓞 K) (𝓞 L)) I.1 J.1)

lemma lb_up_fixed [IsGalois K L] (hf : LBF L d ≠ ⊤) (g : L ≃ₐ[K] L) (I : lbRay K d) :
    g • lbI hf (lbUp L d I) = lbI hf (lbUp L d I) := by
  rw [lb_move]
  apply congrArg (lbI hf)
  apply Subtype.ext
  have hh : (MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) g).comp
      (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) (𝓞 L) :=
    RingHom.ext fun x => smul_algebraMap g x
  change g • I.1.map (algebraMap (𝓞 K) (𝓞 L)) = I.1.map (algebraMap (𝓞 K) (𝓞 L))
  rw [Ideal.pointwise_smul_def,Ideal.map_map,hh]

lemma lb_desc_coprime (I : Ideal (𝓞 K))
    (h : IsCoprime (I.map (algebraMap (𝓞 K) (𝓞 L))) (LBF L d)) :
    IsCoprime I (LBF K d) := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.map_injective_of_faithfullyFlat (B := 𝓞 L)
  rw [Ideal.map_sup,Ideal.map_top,LBF,Ideal.map_span,Set.image_singleton,map_natCast]
  exact h.sup_eq

end MovingIdeals


lemma lb_unramified (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (d : ℕ) (hd : (NumberField.discr L).natAbs ∣ d)
    (P : Ideal (𝓞 L)) (hp : P.IsMaximal) (hc : IsCoprime P (LBF L d)) :
    P.ramificationIdx (𝓞 K) = 1 := by
  letI : P.IsMaximal := hp
  obtain ⟨p, _, _, hm, hprime, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpd : ¬ (p : ℤ) ∣ NumberField.discr L := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    intro h
    obtain ⟨a, ha⟩ := dvd_trans h hd
    have hle : LBF L d ≤ P := by
      rw [LBF, Ideal.span_singleton_le_iff_mem, ha, Nat.cast_mul]
      exact P.mul_mem_right _ hm
    exact hp.ne_top ((sup_eq_left.mpr hle).symm.trans hc.sup_eq)
  have hz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hprime)
  letI : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hz).mp hpd P hp.isPrime
      (by simpa only [Int.cast_natCast] using hm)
  letI : Algebra.IsUnramifiedAt (𝓞 K) P :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ P
  exact Ideal.ramificationIdx_eq_one P (𝓞 K)

open scoped Pointwise in
private lemma lb_le_map_prime (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ 0)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] (he : P.ramificationIdx (𝓞 K) = 1)
    (I : Ideal (𝓞 L)) (hIP : I ≤ P) (hs : ∀ g : L ≃ₐ[K] L, g • I = I) :
    I ≤ p.map (algebraMap (𝓞 K) (𝓞 L)) := by
  let s := (p.primesOver (𝓞 L)).toFinset
  have hq (Q : Ideal (𝓞 L)) (hQ : Q ∈ s) :
      Q.IsMaximal ∧ I ≤ Q ∧ Q.ramificationIdx (𝓞 K) = 1 := by
    have h : Q ∈ p.primesOver (𝓞 L) := Set.mem_toFinset.mp hQ
    haveI : Q.IsPrime := h.1
    haveI : Q.LiesOver p := h.2
    refine ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q (L ≃ₐ[K] L)
      have hle : g • I ≤ g • P := Ideal.pointwise_smul_le_pointwise_smul_iff.mpr hIP
      rwa [hs g, hg] at hle
    · exact (Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q (L ≃ₐ[K] L)).symm.trans he
  have hpow : (∏ Q ∈ s, Q ^ Q.ramificationIdx (𝓞 K)) = ∏ Q ∈ s, Q := by
    refine Finset.prod_congr rfl fun Q hQ => ?_
    rw [(hq Q hQ).2.2, pow_one]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp, hpow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun Q : Ideal (𝓞 L) => Q)]
  · exact le_iInf fun Q => le_iInf fun hQ => (hq Q hQ).2.1
  · intro Q hQ R hR hne
    haveI : Q.IsMaximal := (hq Q hQ).1
    haveI : R.IsMaximal := (hq R hR).1
    exact Ideal.isCoprime_of_isMaximal hne

open scoped Pointwise in
lemma lb_integral_descent (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (d : ℕ) (hd : 1 < d)
    (hu : ∀ P : Ideal (𝓞 L), P.IsMaximal → IsCoprime P (LBF L d) →
      P.ramificationIdx (𝓞 K) = 1)
    (I : Ideal (𝓞 L)) (hi : IsCoprime I (LBF L d))
    (hs : ∀ g : L ≃ₐ[K] L, g • I = I) :
    ∃ J : Ideal (𝓞 K), J.map (algebraMap (𝓞 K) (𝓞 L)) = I := by
  revert hi hs
  induction I using IsNoetherian.induction with | hgt I ih =>
  change Ideal (𝓞 L) at I
  intro hi hs
  by_cases htop : I = ⊤
  · exact ⟨⊤, (Ideal.map_top _).trans htop.symm⟩
  have hi0 : I ≠ 0 := by
    intro h
    apply (lb_mod_ne L d hd).2
    simpa only [h, Ideal.zero_eq_bot, bot_sup_eq] using hi.sup_eq
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I htop
  have hP0 : P ≠ ⊥ := fun h => hi0 (le_bot_iff.mp (hIP.trans h.le))
  let p := P.under (𝓞 K)
  have hp0 : p ≠ 0 := Ideal.under_ne_bot (𝓞 K) hP0
  have he := hu P hP (hi.of_isCoprime_of_dvd_left (Ideal.dvd_iff_le.mpr hIP))
  let T := p.map (algebraMap (𝓞 K) (𝓞 L))
  have hIT : I ≤ T := lb_le_map_prime K L p hp0 P he I hIP hs
  have hTP : T ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hT0 : T ≠ 0 := Ideal.map_ne_bot_of_ne_bot hp0
  have hfix (g : L ≃ₐ[K] L) : g • T = T := by
    have hh : (MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) g).comp
        (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) (𝓞 L) :=
      RingHom.ext fun x => smul_algebraMap g x
    dsimp only [T]
    rw [Ideal.pointwise_smul_def, Ideal.map_map, hh]
  obtain ⟨J, hj⟩ := Ideal.dvd_iff_le.mpr hIT
  have hj0 : J ≠ 0 := fun h => hi0 (hj.trans (by rw [h, mul_zero]))
  have hIJ : I < J := by
    refine lt_of_le_of_ne (hj.le.trans Ideal.mul_le_right) fun h => ?_
    have ht : T = 1 := mul_right_cancel₀ hj0 (hj.symm.trans (h.trans (one_mul J).symm))
    rw [ht, Ideal.one_eq_top] at hTP
    exact hP.ne_top (top_le_iff.mp hTP)
  have hjc : IsCoprime J (LBF L d) := by
    rw [hj] at hi
    exact hi.of_mul_left_right
  have hjs (g : L ≃ₐ[K] L) : g • J = J := by
    apply mul_left_cancel₀ hT0
    have h := hs g
    rwa [hj, smul_mul', hfix g] at h
  obtain ⟨R, hR⟩ := ih J hIJ hjc hjs
  exact ⟨p * R, by rw [Ideal.map_mul, hR, hj]⟩

lemma lb_fixed_fraction {S W X G : Type} [CommMonoid S] [CommMonoid W] [CommGroup X]
    [Group G] [Fintype G] [MulDistribMulAction G X] (s : G)
    (f : S →* X) (e : W →* X)
    (ht : ∀ (g : G) i, ∃ j, g • f i = f j)
    (hf : ∀ i, s • f i = f i → ∃ j, f i = e j)
    (x : X) (hx : x ∈ lbFrac f) (hs : s • x = x) : x ∈ lbFrac e := by
  obtain ⟨i,j,hij⟩ := hx
  choose t h using (fun g : G => ht g j)
  let b := ∏ g, t g
  let a := i * ∏ g ∈ Finset.univ.erase (1 : G), t g
  have he : x*f b = f a := by
    have hi : f (t 1) = f j := (h 1).symm.trans (one_smul G _)
    unfold a b
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G)),map_mul,map_mul,hi,
      ← mul_assoc,hij,div_mul_cancel]
  have hb : s • f b = f b := by
    have hb' : f b = lbN G X (f j) := by
      unfold b
      rw [map_prod,lbN_apply]
      exact Finset.prod_congr rfl fun g _ => (h g).symm
    rw [hb',lb_invariant]
  have ha : s • f a = f a := by rw [← he,smul_mul',hs,hb]
  obtain ⟨i',hi'⟩ := hf a ha
  obtain ⟨j',hj'⟩ := hf b hb
  exact ⟨i',j',by rw [← hi',← hj',← he,mul_div_cancel_right]⟩

namespace LBData
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

def base : lbRay K D.level →* LBJ L := (lbI (D.proper L)).comp (lbUp L D.level)

lemma desc (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g)
    (I : lbRay L D.level) (hi : s • lbI (D.proper L) I = lbI (D.proper L) I) :
    ∃ J, lbI (D.proper L) I = D.base J := by
  have hf (g : L ≃ₐ[K] L) : g • I.1 = I.1 := by
    have he := lb_fixed _ _ s hs _ ((lbD_mem _ _ s _).mpr hi) g
    rw [lb_move] at he
    exact congrArg Subtype.val (lb_I_inj (D.proper L) he)
  have hd : (NumberField.discr L).natAbs ∣ D.level := dvd_trans D.hd (dvd_pow_self _ (by decide))
  obtain ⟨J,hJ⟩ := lb_integral_descent K L D.level D.level_gt
    (lb_unramified K L D.level hd) I.1 I.2 hf
  have hj : IsCoprime J (LBF K D.level) := lb_desc_coprime (L := L) J (by rw [hJ]; exact I.2)
  refine ⟨⟨J,hj⟩,?_⟩
  exact congrArg (lbI (D.proper L)) (Subtype.ext hJ.symm)

lemma base_image (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.J ⊓ (lbD (L ≃ₐ[K] L) (LBJ L) s).ker = lbFrac D.base := by
  apply le_antisymm
  · intro x hx
    refine lb_fixed_fraction s (lbI (D.proper L)) D.base
      (fun g i => ⟨lbMove g i,lb_move _ _ _⟩) (D.desc s hs) x hx.1 ((lbD_mem _ _ _ _).mp hx.2)
  · rintro _ ⟨i,j,rfl⟩
    refine ⟨⟨lbUp L _ i,lbUp L _ j,rfl⟩,(lbD_mem _ _ _ _).mpr ?_⟩
    simp only [base,MonoidHom.comp_apply,smul_div',lb_up_fixed]

end LBData

lemma lb_frac_quot {S X : Type} [CommMonoid S] [CommGroup X] (f : S →* X)
    (T : Subgroup X) (h : T.relIndex (lbFrac f) ≠ 0) :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (q : S →* B),
      Function.Surjective q ∧ (∀ i, f i ∈ T → q i = 1) ∧ Nat.card B = T.relIndex (lbFrac f) := by
  let A := lbFrac f
  let N := T.subgroupOf A
  let B := A ⧸ N
  haveI : Finite B := Subgroup.index_ne_zero_iff_finite.mp (show N.index ≠ 0 from h)
  let j : S →* A := f.codRestrict A (lb_frac_mem f)
  let p := QuotientGroup.mk' N
  let q : S →* B := p.comp j
  refine ⟨B,inferInstance,inferInstance,q,?_,?_,rfl⟩
  · intro z
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨i,k,he⟩ := x.property
    have ht : x = j i / j k := Subtype.ext he
    have hk : q k ^ (Nat.card B - 1) = (q k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one']
    refine ⟨i*k^(Nat.card B-1),?_⟩
    rw [map_mul,map_pow,hk,← hx,ht,map_div,div_eq_mul_inv]
    rfl
  · intro i hi
    exact (QuotientGroup.eq_one_iff (j i)).mpr hi

private lemma lb_intprod (K L G : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Group G] [Fintype G]
    [MulSemiringAction G L] [IsGaloisGroup G K L] (x : 𝓞 L) :
    algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) x) =
      ∏ g : G, g • x := by
  letI : IsGalois K L := IsGaloisGroup.isGalois G K L
  apply RingOfIntegers.coe_injective (K := L)
  rw [map_prod]
  change algebraMap K L (algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) x)) =
    ∏ g : G, g • (algebraMap (𝓞 L) L x)
  rw [Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms]
  symm
  apply Fintype.prod_equiv (IsGaloisGroup.mulEquivAlgEquiv G K L).toEquiv
  intro g
  rfl

open scoped Pointwise in
private lemma lb_prod_aux (K L G : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Group G] [Fintype G]
    [MulSemiringAction G L] [IsGaloisGroup G K L]
    (I : Ideal (𝓞 L)) (hi : I ≠ ⊥) :
    (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L)) =
      ∏ g : G, g • I := by
  let X := (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L))
  let Y := ∏ g : G, g • I
  have hxy : X ≤ Y := by
    dsimp only [X, Y]
    rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, lb_intprod K L G]
    exact Ideal.prod_mem_prod fun g _ => Ideal.smul_mem_pointwise_smul g x I hx
  have hn : Ideal.relNorm (𝓞 K) X = Ideal.relNorm (𝓞 K) Y := by
    dsimp only [X, Y]
    rw [Ideal.relNorm_algebraMap, map_prod]
    simp only [Ideal.relNorm_smul, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank' G (𝓞 K) (𝓞 L)]
  have hny : Ideal.relNorm (𝓞 K) Y ≠ 0 := by
    rw [← hn, Ideal.zero_eq_bot, Ne, Ideal.relNorm_eq_bot_iff]
    exact Ideal.map_ne_bot_of_ne_bot (fun h => hi (Ideal.relNorm_eq_bot_iff.mp h))
  obtain ⟨Z, hz⟩ := Ideal.dvd_iff_le.mpr hxy
  have hnz : Ideal.relNorm (𝓞 K) Z = 1 := by
    apply mul_left_cancel₀ hny
    rw [mul_one, ← map_mul, ← hz, hn]
  have hz1 : Z = 1 := by
    rw [Ideal.one_eq_top, Ideal.eq_top_iff_one]
    have h := Ideal.relNorm_le_comap (𝓞 K) Z
    rw [hnz, Ideal.one_eq_top, top_le_iff] at h
    have h1 := (Ideal.eq_top_iff_one _).mp h
    rwa [Ideal.mem_comap, map_one] at h1
  exact hz.trans (by rw [hz1, mul_one])

namespace LBData
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

lemma prime_norm (Q : lbRay K D.level) (P : Ideal (𝓞 L)) (hp : P.IsMaximal)
    (he : P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q.1)
    (hx : ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q.1 ∈ P) :
    D.base Q ∈ D.J.map (lbN (L ≃ₐ[K] L) (LBJ L)) := by
  letI : P.IsMaximal := hp
  have hq : Q.1.IsMaximal := by rw [← he]; exact Ideal.IsMaximal.under (𝓞 K) P
  let q : RP K := ⟨Q.1,hq⟩
  let p : RP L := ⟨P,hp⟩
  have he' : q.1 = p.1.under (𝓞 K) := he.symm
  have hnorm : Ideal.relNorm (𝓞 K) P = Q.1 :=
    ub_norm_one p q he' (ub_degree q p he' hx)
  have hle : (lbUp L D.level Q).1 ≤ P :=
    Ideal.map_le_iff_le_comap.mpr he.symm.le
  have hc : IsCoprime P (LBF L D.level) :=
    (show IsCoprime (lbUp L D.level Q).1 _ from (lbUp L D.level Q).2).of_isCoprime_of_dvd_left
      (Ideal.dvd_iff_le.mpr hle)
  let R : lbRay L D.level := ⟨P,hc⟩
  refine ⟨lbI (D.proper L) R,lb_frac_mem _ _,?_⟩
  rw [lbN_apply]
  simp_rw [lb_move]
  rw [← map_prod]
  apply congrArg (lbI (D.proper L))
  apply Subtype.ext
  rw [Submonoid.coe_finsetProd]
  change ∏ g : L ≃ₐ[K] L, g • P = Q.1.map (algebraMap (𝓞 K) (𝓞 L))
  rw [← lb_prod_aux K L (L ≃ₐ[K] L) P (ray_nn (D.proper L) R),hnorm]

end LBData

/-! ## Principal classes and the lower index bound -/

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

lemma principalZ (a : 𝓞 K) (ha : a ≠ 0) (hc : a - 1 ∈ LBF K D.level)
    (hp : ∀ v : LBRam K L, 0 < lbReal K L v (a : K)) (hi : IsCoprime (Ideal.span {a}) (LBF K D.level)) :
    D.base ⟨Ideal.span {a},hi⟩ ∈ (lbZ K L D.R).map (lbP L) := by
  let x := Units.mk0 (a : K) (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
  have hx : lbExt K L x ∈ D.R := by
    apply D.contains' _ (algebraMap (𝓞 K) (𝓞 L) a) rfl
    rw [← map_one (algebraMap (𝓞 K) (𝓞 L)),← map_sub]
    have h := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hc
    rwa [LBF,Ideal.map_span,Set.image_singleton,map_natCast] at h
  refine ⟨lbExt K L x,lb_z_mem K L D.R x hx hp,?_⟩
  apply Units.ext
  rw [lbP,coe_toPrincipalIdeal,base,MonoidHom.comp_apply,lb_I_coe]
  change _ = ((Ideal.span {a}).map (algebraMap (𝓞 K) (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L)
  rw [Ideal.map_span,Set.image_singleton,FractionalIdeal.coeIdeal_span_singleton]
  rfl

def T := (lbZ K L D.R).map (lbP L) ⊔ D.J.map (lbN (L ≃ₐ[K] L) (LBJ L))

end LBData

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

set_option maxHeartbeats 1600000 in
lemma index (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    D.T.relIndex (lbFrac D.base) ≠ 0 ∧
    Nat.card (L ≃ₐ[K] L) ≤ D.T.relIndex (lbFrac D.base) := by
  rw [← D.base_image s hs]
  obtain ⟨hn,hd⟩ := lb_operators s (lbP L) lb_smul_P
  have hj := lb_stable _ _ s D.J (lb_actJ (D.proper L))
  have hu := lb_rel_ratio K L s hs D.R D.actR (LBF L D.level)
    (lb_mod_ne L D.level D.level_gt).1 D.contains
  have hz := lb_z_index K L s hs D.R D.level D.level_gt D.contains
  have hp := lb_z_norm K L s D.R D.actR
  have h := lb_norm_index (lbP L) _ _ _ _ D.R (lbZ K L D.R) D.J hd hn
    (hj.2.trans inf_le_right) (hj.2.trans inf_le_left) hj.1 (lb_hilbert D s hs)
    (lb_z_le K L s hs D.R) hp D.principalR D.ray_index (Nat.card (L ≃ₐ[K] L)) Nat.card_pos
    hu.1 (by dsimp only; rw [hz]; exact hu.2.le)
  exact h.2

end LBData

lemma lb_total {S B : Type} [CommMonoid S] [CommGroup B] (M : Submonoid S) (q : M →* B)
    (hq : Function.Surjective q) :
    ∃ φ : S → B, φ 1 = 1 ∧ (∀ i j, i ∈ M → j ∈ M → φ (i*j) = φ i * φ j) ∧
      (∀ i (hi : i ∈ M), φ i = q ⟨i,hi⟩) ∧ (∀ i, i ∉ M → φ i = 1) ∧
      ∀ b, ∃ i ∈ M, φ i = b := by
  let φ : S → B := fun i => if h : i ∈ M then q ⟨i,h⟩ else 1
  have hv (i : S) (hi : i ∈ M) : φ i = q ⟨i,hi⟩ := dif_pos hi
  refine ⟨φ,(hv 1 M.one_mem).trans (map_one q),?_,hv,fun i h => dif_neg h,?_⟩
  · intro i j hi hj
    rw [hv i hi,hv j hj,hv _ (M.mul_mem hi hj)]
    exact map_mul q ⟨i,hi⟩ ⟨j,hj⟩
  · intro b
    obtain ⟨i,rfl⟩ := hq b
    exact ⟨i.1,i.2,hv _ i.2⟩

namespace LBData
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (D : LBData K L)

set_option maxHeartbeats 1800000 in
lemma realise (s : L ≃ₐ[K] L) (hs : ∀ g, ∃ j : ℕ, s ^ j = g) :
    ∃ (B : Type) (_ : CommGroup B) (_ : Finite B) (φ : Ideal (𝓞 K) → B),
      let f := LBF K D.level
      (φ 1 = 1 ∧
      (∀ I J, IsCoprime I f → IsCoprime J f → φ (I*J) = φ I * φ J) ∧
      (∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ f → (∀ v : LBRam K L, 0 < lbReal K L v (a : K)) →
        φ (Ideal.span {a}) = 1) ∧
      ∀ Q, IsCoprime Q f → (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, x - x ^ Ideal.absNorm Q ∈ P) → φ Q = 1) ∧
      (∀ b : B, ∃ I, IsCoprime I f ∧ φ I = b) ∧ Nat.card (L ≃ₐ[K] L) ≤ Nat.card B := by
  obtain ⟨h0,hc⟩ := D.index s hs
  obtain ⟨B,instB,hfin,q,hq,hk,he⟩ := lb_frac_quot D.base D.T h0
  letI : CommGroup B := instB
  letI : Finite B := hfin
  let f := LBF K D.level
  obtain ⟨φ,ho,hm,hv,hout,hsur⟩ := lb_total (rayM f) q hq
  refine ⟨B,instB,hfin,φ,⟨ho,hm,?_,?_⟩,hsur,hc.trans_eq he.symm⟩
  · intro a ha h hp
    by_cases hi : IsCoprime (Ideal.span {a}) f
    · rw [hv _ hi]
      apply hk
      exact (show (lbZ K L D.R).map (lbP L) ≤ D.T from le_sup_left)
        (D.principalZ a ha h hp hi)
    · exact hout _ hi
  · rintro Q hQ ⟨P,hP,hp,hx⟩
    rw [hv Q hQ]
    apply hk
    exact (show D.J.map (lbN (L ≃ₐ[K] L) (LBJ L)) ≤ D.T from le_sup_right)
      (D.prime_norm ⟨Q,hQ⟩ P hP hp hx)

end LBData

/-! ## Auxiliary moduli -/

/-- Auxiliary moduli with prescribed divisibility of the order, avoiding
any fixed finite set of primes. -/
def H4 : Prop :=
  ∀ q n M : ℕ, 2 ≤ q → 0 < n → 0 < M →
    ∃ m : ℕ, 0 < m ∧ m.Coprime M ∧ ∃ a : (ZMod m)ˣ,
      a.val = (q : ZMod m) ∧ n ∣ orderOf a

lemma am_prime (q p r : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ (∑ j ∈ Finset.range p, (q ^ (p ^ (r-1))) ^ j) := by
  letI : Fact p.Prime := ⟨hp⟩
  let a := q ^ (p ^ (r - 2))
  let b := a ^ p
  let S := ∑ j ∈ Finset.range p, b ^ j
  have he : q ^ (p ^ (r - 1)) = b := by
    rw [show r - 1 = r - 2 + 1 by omega, pow_succ p (r - 2), pow_mul]
  rw [he]
  change ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ l ∣ S
  have ha : 1 < a := Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hq
  have hb : 1 < b := Nat.one_lt_pow hp.ne_zero ha
  have hs : p < S := by
    calc
      p = ∑ _j ∈ Finset.range p, (1 : ℕ) := by simp
      _ < ∑ j ∈ Finset.range p, b ^ j :=
        Finset.sum_lt_sum (fun _ _ => one_le_pow₀ hb.le)
          ⟨1, Finset.mem_range.mpr hp.one_lt, by simpa only [pow_one] using hb⟩
  by_cases h : p ∣ S
  · have hgeom (n x : ℕ) (hx : 1 ≡ x [MOD n]) :
        p ≡ (∑ j ∈ Finset.range p, x ^ j) [MOD n] := by
      have hsum : (∑ j ∈ Finset.range p, (1 : ℕ) ^ j) ≡
          (∑ j ∈ Finset.range p, x ^ j) [MOD n] :=
        Nat.ModEq.sum fun j _ => hx.pow j
      simpa using hsum
    have ha₁ : 1 ≡ a [MOD p] := by
      have hz : (∑ j ∈ Finset.range p, (b : ZMod p) ^ j) = 0 := by
        simpa only [S, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff S p).mpr h
      have ht := geom_sum_mul (b : ZMod p) p
      rw [hz, zero_mul, ZMod.pow_card] at ht
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      simpa only [b, Nat.cast_pow, ZMod.pow_card] using (sub_eq_zero.mp ht.symm).symm
    have hd : p ∣ (∑ j ∈ Finset.range p, a ^ j) :=
      Nat.modEq_zero_iff_dvd.mp ((hgeom p a ha₁).symm.trans (dvd_refl p).modEq_zero_nat)
    have hb₂ : 1 ≡ b [MOD p ^ 2] := by
      apply (Nat.modEq_iff_dvd' hb.le).mpr
      change p ^ 2 ∣ a ^ p - 1
      rw [← geom_sum_mul_of_one_le ha.le p, pow_two]
      exact Nat.mul_dvd_mul hd ha₁.dvd'
    have hnp : ¬ p ^ 2 ∣ S := by
      intro hd₂
      have hpp : p ^ 2 ∣ p :=
        Nat.modEq_zero_iff_dvd.mp ((hgeom _ _ hb₂).trans hd₂.modEq_zero_nat)
      have hlt : p < p ^ 2 := by
        simpa only [mul_one, pow_two] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      exact hlt.not_ge (Nat.le_of_dvd hp.pos hpp)
    obtain ⟨m, hm⟩ := h
    have hm₁ : m ≠ 1 := by
      intro hu
      rw [hu, mul_one] at hm
      exact hs.ne hm.symm
    obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd hm₁
    refine ⟨l, hl, ?_, hlm.trans ?_⟩
    · intro heq
      subst l
      apply hnp
      rw [hm, pow_two]
      exact Nat.mul_dvd_mul_left p hlm
    · rw [hm]
      exact dvd_mul_left _ _
  · obtain ⟨l, hl, hls⟩ := Nat.exists_prime_and_dvd (hp.one_lt.trans hs).ne'
    exact ⟨l, hl, fun heq => h (heq ▸ hls), hls⟩

lemma am_prime_power (q p e M : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime M ∧
      ∃ a : (ZMod m)ˣ, a.val = (q : ZMod m) ∧ p^e ∣ orderOf a := by
  let n := M + e + 1
  obtain ⟨l, hl, hlp, hdiv⟩ := am_prime q p (n + 1) hq hp (by unfold n; omega)
  letI : Fact l.Prime := ⟨hl⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hs : (∑ j ∈ Finset.range p, ((q : ZMod l) ^ (p ^ n)) ^ j) = 0 := by
    simpa only [Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ l).mpr hdiv
  have hne : (q : ZMod l) ^ (p ^ n) ≠ 1 := by
    intro he
    have hz : (p : ZMod l) = 0 := by
      simpa only [he, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hs
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp ((ZMod.natCast_eq_zero_iff p l).mp hz))
  have hfin : (q : ZMod l) ^ (p ^ (n + 1)) = 1 := by
    rw [pow_succ p, pow_mul]
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hs, zero_mul]
  have ho : orderOf (q : ZMod l) = p ^ (n + 1) := orderOf_eq_prime_pow hne hfin
  have hlt : M < l := calc
    M ≤ n + 1 := by unfold n; omega
    _ < p ^ (n + 1) := Nat.lt_pow_self hp.one_lt
    _ = orderOf (q : ZMod l) := ho.symm
    _ ≤ Fintype.card (ZMod l) := orderOf_le_card_univ
    _ = l := ZMod.card l
  have hu : IsUnit (q : ZMod l) := by
    apply (isUnit_pow_iff (pow_ne_zero (n + 1) hp.ne_zero)).mp
    rw [hfin]
    exact isUnit_one
  refine ⟨l, hl.pos, hl.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hM h)),
    hu.unit, hu.unit_spec, ?_⟩
  rw [← orderOf_units, hu.unit_spec, ho]
  exact pow_dvd_pow p (by unfold n; omega)

private lemma am_reduce_order {m n q : ℕ} (h : n ∣ m)
    (u : (ZMod m)ˣ) (v : (ZMod n)ˣ)
    (hu : u.val = (q : ZMod m)) (hv : v.val = (q : ZMod n)) :
    orderOf v ∣ orderOf u := by
  have he : ZMod.unitsMap h u = v := by
    apply Units.ext
    change ZMod.castHom h (ZMod n) u.val = v.val
    rw [hu, hv, map_natCast]
  rw [← he]
  exact orderOf_map_dvd (ZMod.unitsMap h) u

lemma am_all (q n M : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime M ∧ ∃ a : (ZMod m)ˣ,
      a.val = (q : ZMod m) ∧ n ∣ orderOf a := by
  revert hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact fun hn => (Nat.lt_irrefl 0 hn).elim
  | prime_pow p e hp =>
    exact fun _ => am_prime_power q p e M hq hp hM
  | coprime a b ha hb hab ia ib =>
    intro _
    obtain ⟨r, hr, hrM, u, hu, hau⟩ := ia (zero_lt_one.trans ha)
    obtain ⟨s, hs, hsM, v, hv, hbv⟩ := ib (zero_lt_one.trans hb)
    have hqr : q.Coprime r := (ZMod.isUnit_iff_coprime q r).mp ⟨u, hu⟩
    have hqs : q.Coprime s := (ZMod.isUnit_iff_coprime q s).mp ⟨v, hv⟩
    let w := ZMod.unitOfCoprime q (hqr.mul_right hqs)
    have hw : w.val = (q : ZMod (r * s)) := rfl
    refine ⟨r * s, Nat.mul_pos hr hs, hrM.mul_left hsM, w, hw,
      hab.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact hau.trans (am_reduce_order (dvd_mul_right r s) w u hw hu)
    · exact hbv.trans (am_reduce_order (dvd_mul_left s r) w v hw hv)

/-! ## Comparison at two moduli -/

lemma ar_gen {G : Type} [Group G] [Finite G] {a : G} {k : ℕ}
    (hk : k.Coprime (orderOf a)) : ∃ r : ℕ, (a^k)^r = a :=
  mem_powers_iff_mem_zpowers.mpr (mem_zpowers_pow_iff.mpr hk)

lemma ar_order_power {C U : Type} [Group C] [Group U] [Finite C] [Finite U]
    {s : C} {a : U} (h : orderOf s ∣ orderOf a) (j : ℕ) :
    orderOf (s^j) ∣ orderOf (a^j) := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← pow_mul]
  refine orderOf_dvd_iff_pow_eq_one.mp ?_
  exact h.trans (orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one]))

/-- Once a pair over a generator occurs, the order bound makes the
second projection injective. -/
lemma ar_graph {B U : Type} [Group B] [Group U] [Finite B] [Finite U]
    (S : Subgroup (B × U)) (a : U) (hs : Nat.card S ≤ orderOf a) (b : B) (hb : (b,a) ∈ S)
    (x : B) (j : ℕ) (hx : (x, a^j) ∈ S) : x = b^j := by
  let y := (b,a)
  have hle : Subgroup.zpowers y ≤ S := Subgroup.zpowers_le.mpr hb
  have h1 : orderOf a ≤ orderOf y :=
    Nat.le_of_dvd (orderOf_pos _) (orderOf_map_dvd (MonoidHom.snd B U) y)
  have he : Subgroup.zpowers y = S := Subgroup.eq_of_le_of_card_ge hle
    (by rw [Nat.card_zpowers]; exact hs.trans h1)
  have h2 : orderOf y = orderOf a := le_antisymm (by rwa [← he, Nat.card_zpowers] at hs) h1
  rw [← he] at hx
  obtain ⟨r, hr⟩ : ∃ r : ℕ, y ^ r = (x,a^j) := mem_powers_iff_mem_zpowers.mpr hx
  have hr' : a ^ r = a^j := congrArg Prod.snd hr
  have hpow : y^r = y^j := pow_eq_pow_iff_modEq.mpr (h2.symm ▸ pow_eq_pow_iff_modEq.mp hr')
  exact congrArg Prod.fst (hr.symm.trans hpow)

lemma ar_crt {m n : ℕ} (hc : m.Coprime n) (a : (ZMod m)ˣ) (b : (ZMod n)ˣ) :
    ∃ y : (ZMod (m*n))ˣ, orderOf b ∣ orderOf y ∧
      (∀ k i : ℕ, (y^k)^i = y → (a^k)^i = a ∧ (b^k)^i = b) ∧
      ∀ q k : ℕ, (q : ZMod (m*n)) = (y^k).val →
        (q : ZMod m) = (a^k).val ∧ (q : ZMod n) = (b^k).val := by
  let e := ZMod.chineseRemainder hc
  let h : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let y := h.symm (a,b)
  have hy : h y = (a,b) := h.apply_symm_apply _
  refine ⟨y, ?_, ?_, ?_⟩
  · have h0 := orderOf_map_dvd ((MonoidHom.snd _ _).comp h.toMonoidHom) y
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hy, MonoidHom.coe_snd] using h0
  · intro k i hi
    have h0 := congrArg h hi
    rw [map_pow, map_pow, hy] at h0
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  intro q k hq
  have hp : h (y^k) = (a^k,b^k) := by rw [map_pow, hy]; rfl
  have hval : e ((y^k).val) = ((a^k).val,(b^k).val) :=
    congrArg (fun z => (z.1.val,z.2.val)) hp
  rw [← hq, map_natCast] at hval
  exact Prod.mk.inj hval

set_option maxHeartbeats 650000 in
/-- Compare the quotients for two auxiliary moduli. A single weak
Frobenius witness for the product synchronises their two generators. -/
lemma ar_align {X C B : Type} [Group C] [Finite C] [CommGroup B] [Finite B]
    (s : C) (N : X → ℕ) (φ : X → B) (R : X → C → Prop)
    (hg : ∀ x g, R x g → 2 ≤ N x) (hsplit : ∀ x, R x 1 → φ x = 1)
    (M : ℕ) (hM : 0 < M)
    (hS : ∀ m : ℕ, 0 < m → m.Coprime M →
      ∀ (g : C) (a : (ZMod m)ˣ), orderOf g ∣ orderOf a →
        ∃ S : Subgroup (B × (ZMod m)ˣ), Nat.card S ≤ orderOf a ∧
          ∀ x k, R x (g^(k : ℕ)) → (N x : ZMod m) = (a^k).val → (φ x, a^k) ∈ S)
    (hF : ∀ m : ℕ, 0 < m → m.Coprime M →
      ∀ (g : C) (a : (ZMod m)ˣ), orderOf g ∣ orderOf a →
        ∃ (x : X) (k : ℕ), k.Coprime (orderOf a) ∧ R x (g^k) ∧
          (N x : ZMod m) = (a^k).val)
    (haux : H4) :
    ∃ b : B, b^(orderOf s) = 1 ∧ ∀ x (j : ℕ), R x (s^j) → φ x = b^j := by
  obtain ⟨m, hm, hmc, a, _, ha⟩ := haux 2 (orderOf s) M le_rfl (orderOf_pos _) hM
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨S, hs, hmem⟩ := hS m hm hmc s a ha
  obtain ⟨x, k, hk, hx, he⟩ := hF m hm hmc s a ha
  obtain ⟨r, hr⟩ := ar_gen hk
  let b := φ x ^ r
  have hb : (b,a) ∈ S := by
    have h := S.pow_mem (hmem x k hx he) r
    change (φ x ^ r, (a^k)^r) ∈ S at h
    rwa [hr] at h
  refine ⟨b, ?_, ?_⟩
  · let d := orderOf s
    obtain ⟨y, l, hl, hy, hy'⟩ := hF m hm hmc (s^d) (a^d) (ar_order_power ha d)
    obtain ⟨v, hv⟩ := ar_gen hl
    have hu := hsplit y (by simpa [d, pow_orderOf_eq_one] using hy)
    have h0 := hmem y (d*l) (by rwa [pow_mul]) (by rwa [pow_mul])
    rw [hu, pow_mul] at h0
    have h := S.pow_mem h0 v
    change ((1 : B)^v, ((a^d)^l)^v) ∈ S at h
    rw [one_pow, hv] at h
    exact (ar_graph S a hs b hb 1 d h).symm
  · intro z j hz
    obtain ⟨n, hn, hnm, u, hu, hs'⟩ :=
      haux (N z) (orderOf s) (m*M) (hg _ _ hz) (orderOf_pos _) (mul_pos hm hM)
    letI : NeZero n := ⟨hn.ne'⟩
    letI : NeZero (m*n) := ⟨(mul_pos hm hn).ne'⟩
    obtain ⟨hnm', hnc⟩ := Nat.coprime_mul_iff_right.mp hnm
    obtain ⟨T, ht, htmem⟩ := hS n hn hnc (s^j) u ((orderOf_pow_dvd _).trans hs')
    have ht0 : (φ z,u) ∈ T := by
      simpa only [pow_one] using htmem z 1 (by rwa [pow_one]) (by rw [pow_one, hu])
    obtain ⟨v, hv, hpowers, hcrt⟩ := ar_crt hnm'.symm (a^j) u
    obtain ⟨w, l, hl, hw, hvl⟩ := hF (m*n) (mul_pos hm hn) (hmc.mul_left hnc)
      (s^j) v ((orderOf_pow_dvd _).trans (hs'.trans hv))
    obtain ⟨hv1, hv2⟩ := hcrt (N w) l hvl
    obtain ⟨i, hi⟩ := ar_gen hl
    have h3 := S.pow_mem (hmem w (j*l) (by rwa [pow_mul]) (by rwa [pow_mul])) i
    have h4 := T.pow_mem (htmem w l hw hv2) i
    have hvi := hpowers l i hi
    change (φ w ^ i, (a^(j*l))^i) ∈ S at h3
    change (φ w ^ i, (u^l)^i) ∈ T at h4
    rw [pow_mul, hvi.1] at h3
    rw [hvi.2] at h4
    have h0 := ar_graph T u ht (φ z) ht0 (φ w ^ i) 1 (by rwa [pow_one])
    rw [pow_one] at h0
    exact h0.symm.trans (ar_graph S a hs b hb _ j h3)

lemma ar_generate {K B : Type} [Field K] [NumberField K] [CommGroup B]
    (f : Ideal (𝓞 K)) (hf : f ≠ ⊤) (φ : Ideal (𝓞 K) → B)
    (hone : φ 1 = 1) (hm : ∀ I J, IsCoprime I f → IsCoprime J f → φ (I*J) = φ I * φ J)
    (b : B) (h : ∀ Q : Ideal (𝓞 K), Q.IsMaximal → IsCoprime Q f → ∃ j : ℕ, φ Q = b^j)
    (I : Ideal (𝓞 K)) : IsCoprime I f → ∃ j : ℕ, φ I = b^j := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun hi => (hf (Ideal.isUnit_iff.mp (isCoprime_zero_left.mp hi))).elim
  | h₂ u hu =>
    have he : u = 1 := (Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm
    exact fun _ => ⟨0, by rw [he, hone, pow_zero]⟩
  | h₃ I P _ hp ih =>
    intro hi
    obtain ⟨k, hk⟩ := ih hi.of_mul_left_right
    obtain ⟨j, hj⟩ := h P ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero) hi.of_mul_left_left
    exact ⟨j+k, by rw [hm _ _ hi.of_mul_left_left hi.of_mul_left_right, hj, hk, pow_add]⟩

lemma ar_inverse {B C : Type} [CommGroup B] [Finite B] [Group C] [Finite C]
    (b : B) (s : C) (hcard : Nat.card C ≤ Nat.card B) (hb : b^(orderOf s) = 1)
    (h : ∀ x : B, ∃ j : ℕ, x = b^j) :
    ∃ F : B → C, ∀ j : ℕ, F (b^j) = s^j := by
  have hsur : Function.Surjective (fun g : Subgroup.zpowers b => g.val) := by
    intro x
    obtain ⟨j,rfl⟩ := h x
    exact ⟨⟨b^j, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩,rfl⟩
  have hle := Nat.card_le_card_of_surjective _ hsur
  rw [Nat.card_zpowers] at hle
  have he : orderOf s = orderOf b :=
    le_antisymm ((Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard s)).trans (hcard.trans hle))
      (Nat.le_of_dvd (orderOf_pos _) (orderOf_dvd_of_pow_eq_one hb))
  choose e he' using h
  refine ⟨fun x => s ^ (e x), fun j => ?_⟩
  exact pow_eq_pow_iff_modEq.mpr (by rw [he]; exact pow_eq_pow_iff_modEq.mp (he' _).symm)

lemma ar_norm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L]
    (f : Ideal (𝓞 K)) (hf : f ≠ ⊤)
    (Q : Ideal (𝓞 K)) (g : L ≃ₐ[K] L)
    (h : IsCoprime Q f ∧ (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, g • x - x ^ Ideal.absNorm Q ∈ P)) : 2 ≤ Ideal.absNorm Q := by
  have hn : Ideal.absNorm Q ≠ 0 := by
    intro hq
    have he : Q = 0 := Ideal.absNorm_eq_zero_iff.mp hq
    exact hf (Ideal.isUnit_iff.mp (isCoprime_zero_left.mp (he ▸ h.1)))
  have h1 : Ideal.absNorm Q ≠ 1 := by
    intro hq
    obtain ⟨P, hp, he, _⟩ := h.2
    rw [← he] at hq
    have hi := Ideal.absNorm_eq_one_iff.mp hq
    have hu : 1 ∈ P.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      hi ▸ (by trivial)
    exact hp.ne_top (P.eq_top_iff_one.mpr (by simpa using Ideal.mem_comap.mp hu))
  omega

lemma qc_lift (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (Q : Ideal (𝓞 K)) (hQ : Q.IsMaximal) :
    ∃ (P : Ideal (𝓞 L)) (a : L ≃ₐ[K] L), P.IsMaximal ∧
      P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
      ∀ x : 𝓞 L, a • x - x ^ Ideal.absNorm Q ∈ P := by
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) Q
    ((RingOfIntegers.ker_algebraMap_eq_bot K L).le.trans bot_le)
  change P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q at hPQ
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) P
  refine ⟨P,a,hP,hPQ,fun x => ?_⟩
  have frob : a • x - x ^ Ideal.absNorm (P.comap (algebraMap (𝓞 K) (𝓞 L))) ∈ P := ha x
  rwa [hPQ] at frob

lemma qc_mult {K : Type} [Field K] [NumberField K] (w : Ideal (𝓞 K) → ℂˣ)
    (f : Ideal (𝓞 K)) (ho : w 1 = 1)
    (hm : ∀ I J, IsCoprime I f → IsCoprime J f → w (I * J) = w I * w J)
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) (hc : IsCoprime I f) :
    ((normalizedFactors I).map w).prod = w I := by
  have h (t : Multiset (Ideal (𝓞 K))) (ht : IsCoprime t.prod f) : (t.map w).prod = w t.prod := by
    induction t using Multiset.induction_on with
    | empty => rw [Multiset.map_zero, Multiset.prod_zero, Multiset.prod_zero, ho]
    | cons a t ih =>
      rw [Multiset.prod_cons] at ht
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih ht.of_mul_left_right,
        hm _ _ ht.of_mul_left_left ht.of_mul_left_right]
  simpa only [Ideal.prod_normalizedFactors_eq_self hI] using h (normalizedFactors I)
    (by rwa [Ideal.prod_normalizedFactors_eq_self hI])

/-! ## Cyclic reciprocity over a number field -/

def QCReciprocity : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (s : L ≃ₐ[K] L), (∀ g, ∃ j : ℕ, s ^ j = g) →
    ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, ∃ (d : ℕ) (w : Ideal (𝓞 K) → ℂˣ), 0 < d ∧
      (∀ P : Ideal (𝓞 L), P.IsMaximal →
        let Q := P.comap (algebraMap (𝓞 K) (𝓞 L))
        IsCoprime Q (Ideal.span {(d : 𝓞 K)}) →
        ∀ g : L ≃ₐ[K] L, (∀ x : 𝓞 L, g • x - x ^ Ideal.absNorm Q ∈ P) → w Q = χ g) ∧
      (∀ a : 𝓞 K, a ≠ 0 → (d : 𝓞 K) ∣ a - 1 →
        (∀ v : LBRam K L, 0 < lbReal K L v (a : K)) →
        ((normalizedFactors (Ideal.span {a})).map w).prod = 1)

set_option maxHeartbeats 1800000 in
lemma qc_rec (hu : QCUpper) (hw : QCWeak) : QCReciprocity := by
  intro K L _ _ _ _ _ _ s hgen χ
  obtain ⟨D⟩ := lb_lattice K L
  let f := LBF K D.level
  obtain ⟨hf0, hf⟩ := lb_mod_ne K D.level D.level_gt
  obtain ⟨B,instB,hfin,φ,hφ,hsur,hcard⟩ := D.realise s hgen
  letI : CommGroup B := instB
  letI : Finite B := hfin
  obtain ⟨hone, hmul, hprin, hsplit⟩ := hφ
  obtain ⟨M, hM, hS⟩ := hu K L f B φ hf0 hf
    ⟨hone, hmul, fun a ha hc hp => hprin a ha hc (fun v => hp _), hsplit⟩
  obtain ⟨N, hN, hW⟩ := hw K L f hf0
  let R (Q : Ideal (𝓞 K)) (a : L ≃ₐ[K] L) := IsCoprime Q f ∧ (∃ P : Ideal (𝓞 L), P.IsMaximal ∧
        P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
        ∀ x : 𝓞 L, a • x - x ^ Ideal.absNorm Q ∈ P)
  obtain ⟨b, hb, he⟩ := ar_align s Ideal.absNorm φ R (ar_norm f hf)
    (fun Q h => hsplit Q h.1 (by simpa only [one_smul] using h.2)) (M*N) (mul_pos hM hN)
    (by
      intro m hm hc g a h
      obtain ⟨S,h1,h2⟩ := hS m hm (Nat.coprime_mul_iff_right.mp hc).1 g a h
      exact ⟨S,h1,fun Q k hQ => h2 Q k hQ.1 hQ.2⟩)
    (by
      intro m hm hc g a h
      obtain ⟨Q,k,hk,hQ,hg,ha⟩ := hW m hm (Nat.coprime_mul_iff_right.mp hc).2 g a h
      exact ⟨Q,k,hk,⟨hQ,hg⟩,ha⟩) am_all
  have hprime (Q : Ideal (𝓞 K)) (hq : Q.IsMaximal) (h : IsCoprime Q f) : ∃ j : ℕ, φ Q = b^j := by
    obtain ⟨P,g,hp,hc,hg⟩ := qc_lift K L Q hq
    obtain ⟨j,rfl⟩ := hgen g
    exact ⟨j, he Q j ⟨h,P,hp,hc,hg⟩⟩
  have hpow (x : B) : ∃ j : ℕ, x = b^j := by
    obtain ⟨I,hI,rfl⟩ := hsur x
    exact ar_generate f hf φ hone hmul b hprime I hI
  obtain ⟨F, hF⟩ := ar_inverse b s hcard hb hpow
  let w (I : Ideal (𝓞 K)) := χ (F (φ I))
  have h0 : F 1 = 1 := by simpa only [pow_zero] using hF 0
  refine ⟨D.level,w,lt_trans Nat.zero_lt_one D.level_gt,?_,?_⟩
  · intro P hp Q hQ g hg
    obtain ⟨j,rfl⟩ := hgen g
    exact congrArg χ ((congrArg F (he Q j ⟨hQ,P,hp,rfl,hg⟩)).trans (hF j))
  · intro a ha hc hp
    have hα : a - 1 ∈ f := Ideal.mem_span_singleton.mpr hc
    have hi : IsCoprime (Ideal.span {a}) f := by
      rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
      have hv : a ∈ Ideal.span {a} ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
      have ht : a - 1 ∈ Ideal.span {a} ⊔ f := Ideal.mem_sup_right hα
      simpa only [sub_sub_cancel] using (Ideal.span {a} ⊔ f).sub_mem hv ht
    have ho : w 1 = 1 := by unfold w; rw [hone,h0,map_one]
    have hm (I J) (hI : IsCoprime I f) (hJ : IsCoprime J f) : w (I * J) = w I * w J := by
      obtain ⟨j,hj⟩ := hpow (φ I)
      obtain ⟨k,hk⟩ := hpow (φ J)
      unfold w
      rw [hmul _ _ hI hJ,hj,hk,← pow_add,hF,hF,hF,pow_add,map_mul]
    have hne : Ideal.span {a} ≠ 0 := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
    rw [qc_mult w f ho hm _ hne hi]
    unfold w
    rw [hprin a ha hα hp,h0,map_one]

/-! ## Passage to a character through its kernel -/

lemma qc_project {K L E : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [Algebra L E] [Algebra K E]
    [IsScalarTower K L E] [Normal K L] (P : Ideal (𝓞 E)) (hP : P.IsMaximal)
    (Q : Ideal (𝓞 K)) (hQ : Q = P.comap (algebraMap (𝓞 K) (𝓞 E)))
    (g : E ≃ₐ[K] E) (hg : ∀ x : 𝓞 E, g • x - x ^ Ideal.absNorm Q ∈ P) :
    let R := P.comap (algebraMap (𝓞 L) (𝓞 E))
    R.IsMaximal ∧ R.comap (algebraMap (𝓞 K) (𝓞 L)) = Q ∧
      ∀ x : 𝓞 L, (g.restrictNormal L) • x - x ^ Ideal.absNorm Q ∈ R := by
  let j := algebraMap (𝓞 L) (𝓞 E)
  have he (x : 𝓞 L) : j ((g.restrictNormal L) • x) = g • j x := by
    apply RingOfIntegers.ext
    exact g.restrictNormal_commutes L (x : L)
  refine ⟨Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P, ?_, ?_⟩
  · rw [hQ]
    ext x
    simp only [Ideal.mem_comap, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) (𝓞 E)]
  · intro x
    rw [Ideal.mem_comap, map_sub, map_pow, he]
    exact hg (j x)

lemma qc_quotient (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] (χ : (E ≃ₐ[K] E) →* ℂˣ) :
    let L := IntermediateField.fixedField χ.ker
    ∃ (s : L ≃ₐ[K] L) (ψ : (L ≃ₐ[K] L) →* ℂˣ),
      (∀ g, ∃ j : ℕ, s ^ j = g) ∧ ∀ g : E ≃ₐ[K] E, ψ (g.restrictNormal L) = χ g := by
  let L := IntermediateField.fixedField χ.ker
  let e := IsGalois.normalAutEquivQuotient χ.ker
  let r := QuotientGroup.quotientKerEquivRange χ
  letI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_surjective (r.symm.trans e) (r.symm.trans e).surjective
  obtain ⟨s, hs⟩ := IsCyclic.exists_monoid_generator (α := L ≃ₐ[K] L)
  refine ⟨s,χ.range.subtype.comp (e.symm.trans r).toMonoidHom,fun g => hs g,fun g => ?_⟩
  change (r (e.symm (e (QuotientGroup.mk g)))).val = χ g
  rw [e.symm_apply_apply]
  rfl

def QCCharacter : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E] (χ : (E ≃ₐ[K] E) →* ℂˣ),
    ∃ (d : ℕ) (w : Ideal (𝓞 K) → ℂˣ), 0 < d ∧
      (∀ P : Ideal (𝓞 E), P.IsMaximal →
        let Q := P.comap (algebraMap (𝓞 K) (𝓞 E))
        IsCoprime Q (Ideal.span {(d : 𝓞 K)}) →
        ∀ g : E ≃ₐ[K] E, (∀ x : 𝓞 E, g • x - x ^ Ideal.absNorm Q ∈ P) → w Q = χ g) ∧
      (∀ a : 𝓞 K, a ≠ 0 → (d : 𝓞 K) ∣ a - 1 →
        (∀ τ : K →+* ℝ, τ (a : K) < 0 → ∃ (ξ : E →+* ℂ) (g : E ≃ₐ[K] E),
          (∀ x, ξ (algebraMap K E x) = (τ x : ℂ)) ∧
          (∀ x, ξ (g x) = starRingEnd ℂ (ξ x)) ∧ χ g = 1) →
        ((normalizedFactors (Ideal.span {a})).map w).prod = 1)

open InfinitePlace in
lemma qc_character (hr : QCReciprocity) : QCCharacter := by
  intro K E _ _ _ _ _ _ χ
  let L := IntermediateField.fixedField χ.ker
  obtain ⟨s, ψ, hs, hψ⟩ := qc_quotient K E χ
  obtain ⟨d,w,hd,hf,ha⟩ := hr K L s hs ψ
  refine ⟨d,w,hd,?_,?_⟩
  · intro P hP Q hc g hg
    obtain ⟨hm,he,hh⟩ := qc_project (L := L) P hP Q rfl g hg
    have hv := hf _ hm
    rw [he] at hv
    exact (hv hc _ hh).trans (hψ g)
  · intro a hn hc ht
    apply ha a hn hc
    intro v
    let τ := lbReal K L v
    have h0 : τ (a : K) ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr
      (fun h => hn (RingOfIntegers.ext h))
    by_contra! h
    obtain ⟨ξ,g,hξ,hg,hχ⟩ := ht τ (lt_of_le_of_ne h h0)
    let η := ξ.comp (algebraMap L E)
    have hreal : (InfinitePlace.mk η).IsReal := by
      rw [isReal_mk_iff,ComplexEmbedding.isReal_iff]
      apply RingHom.ext
      intro x
      have he : g (x : E) = x := (IntermediateField.mem_fixedField_iff _ _).mp x.property g hχ
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact (hg (x : E)).symm.trans (congrArg ξ he)
    have he : Complex.ofRealHom.comp τ = η.comp (algebraMap K L) := RingHom.ext fun x => (hξ x).symm
    apply v.property
    rw [← lb_place K L v, he, ← comap_mk, isUnramifiedIn_comap, isUnramified_iff]
    exact Or.inl hreal

/-! ## Adjoining a square root of minus one -/

lemma qc_extension (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
      (_ : Algebra K E) (_ : IsScalarTower F K E) (_ : IsGalois F E) (z : E), z^2 = -1 := by
  let L := CyclotomicField 4 K
  letI : NumberField L := NumberField.of_module_finite K L
  let Ω := AlgebraicClosure L
  letI : IsAlgClosure F Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans F L Ω⟩
  letI : IsGalois F Ω := IsGalois.mk
  let E := IntermediateField.normalClosure F L Ω
  letI : NumberField E := NumberField.of_module_finite F E
  letI : IsGalois F E := IsGalois.normalClosure F L Ω
  letI : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower F K E :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply F L E x, IsScalarTower.algebraMap_apply F K L x]
      rfl
  let i := IsCyclotomicExtension.zeta 4 K L
  have hi : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 K L
  have h2 : i^2 = -1 := by
    have h : (i^2)^2 = 1 := by rw [← pow_mul]; exact hi.pow_eq_one
    exact (sq_eq_one_iff.mp h).resolve_left fun he => (by decide : ¬ 4 ∣ 2) (hi.dvd_of_pow_eq_one _ he)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap L E i, ?_⟩
  rw [← map_pow, h2, map_neg, map_one]

lemma qc_conjugate {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (ξ : E →+* ℂ)
    (he : ∀ x, starRingEnd ℂ (ξ (algebraMap F E x)) = ξ (algebraMap F E x)) :
    ∃ g : E ≃ₐ[F] E, ∀ x, ξ (g x) = starRingEnd ℂ (ξ x) := by
  letI : Algebra F ℂ := (ξ.comp (algebraMap F E)).toAlgebra
  let ψ : E →ₐ[F] ℂ := { ξ with commutes' := fun _ => rfl }
  let θ : E →ₐ[F] ℂ := { (starRingEnd ℂ).comp ξ with commutes' := he }
  let f (g : E ≃ₐ[F] E) := ψ.comp g.toAlgHom
  have h : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨fun g h eq => AlgEquiv.ext fun x => ξ.injective (DFunLike.congr_fun eq x), ?_⟩
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, AlgHom.card]
  obtain ⟨g,hg⟩ := h.surjective θ
  exact ⟨g,fun x => DFunLike.congr_fun hg x⟩

lemma qc_extend {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (u : K →+* ℂ) :
    ∃ ξ : E →+* ℂ, ∀ x, ξ (algebraMap K E x) = u x := by
  letI : Algebra K ℂ := u.toAlgebra
  let ξ : E →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨ξ.toRingHom, ξ.commutes⟩

/-! ## Uniqueness and the action on roots of unity -/

section RelativeFrobenius
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def qcHom (g : K ≃ₐ[F] K) : (𝓞 K) →ₐ[𝓞 F] (𝓞 K) :=
  { (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom with
    commutes' := fun x => RingOfIntegers.ext (g.commutes (x : F)) }

lemma qc_unique (P : Ideal (𝓞 K)) (hp : P.IsMaximal)
    (hd : ((NumberField.discr K).natAbs : 𝓞 K) ∉ P)
    (σ τ : K ≃ₐ[F] K) (hσ : (qcHom σ).IsArithFrobAt P)
    (hτ : (qcHom τ).IsArithFrobAt P) : σ = τ := by
  letI : P.IsMaximal := hp
  obtain ⟨p, _, _, hm, hprime, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rintro ⟨a, ha⟩
    apply hd
    rw [ha, Nat.cast_mul]
    exact P.mul_mem_right _ hm
  have hz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hprime)
  letI : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hz).mp hpd P hp.isPrime
      (by simpa only [Int.cast_natCast] using hm)
  letI : Algebra.IsUnramifiedAt (𝓞 F) P := Algebra.IsUnramifiedAt.of_restrictScalars ℤ P
  have he := hσ.eq_of_isUnramifiedAt hτ P.primeCompl_le_nonZeroDivisors
  have hr : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K)
    intro x
    exact congrArg (fun φ : (𝓞 K) →ₐ[𝓞 F] (𝓞 K) => (φ x : K)) he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hr x

lemma qc_four (z : K) (hz : z^2 = -1) : z^4 = 1 := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hz, neg_sq, one_pow]

lemma qc_frob_four (P : Ideal (𝓞 K)) (h4 : (↑(4 : ℕ) : 𝓞 K) ∉ P)
    (g : K ≃ₐ[F] K) (hg : (qcHom g).IsArithFrobAt P)
    (z : K) (hz : z ^ 2 = -1) : g z = z ^ Ideal.absNorm (P.under (𝓞 F)) := by
  have h := qc_four z hz
  let y : 𝓞 K := ⟨z,IsIntegral.of_pow (R := ℤ) (show 0 < (4 : ℕ) by decide) (h ▸ isIntegral_one)⟩
  have hy : y ^ (4 : ℕ) = 1 := Subtype.ext h
  exact congrArg (fun u : 𝓞 K => (u : K)) (hg.apply_of_pow_eq_one hy h4)

end RelativeFrobenius

/-! ## Twisting the character -/

section TwistedCharacter
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma qc_not_real {z : K} (hz : z ^ 2 = -1) : -z ≠ z := by
  intro h
  have h0 : z = 0 := by
    apply (mul_eq_zero.mp (show (2 : K)*z = 0 by linear_combination -h)).resolve_left
    norm_num
  rw [h0] at hz
  norm_num at hz

lemma qc_flip {z : K} (hz : z ^ 2 = -1) (g : K ≃ₐ[F] K) :
    g z = z ∨ g z = -z := by
  have h : (g z)^2 = z^2 := by rw [← map_pow,hz,map_neg,map_one]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ h

def qcTwist (z : K) (hz : z^2 = -1) (t : ℂˣ) (ht : t*t = 1) :
    (K ≃ₐ[F] K) →* ℂˣ where
  toFun g := if g z = z then 1 else t
  map_one' := if_pos rfl
  map_mul' g h := by
    rw [AlgEquiv.mul_apply]
    have hn := qc_not_real hz
    rcases qc_flip hz h with hh | hh <;> rcases qc_flip hz g with hg | hg <;>
      simp [hh, hg, hn, ht, map_neg]

def qcEps (t : ℂˣ) (n : ℕ) : ℂˣ := if n % 4 = 1 then 1 else t

lemma qc_twist_prime {z : K} (hz : z ^ 2 = -1) (t : ℂˣ) (ht : t*t = 1)
    (g : K ≃ₐ[F] K) (n : ℕ) (hg : g z = z ^ n) :
    qcTwist z hz t ht g = qcEps t n := by
  have ho : orderOf z = 4 := by
    have hd := orderOf_dvd_of_pow_eq_one (qc_four z hz)
    have h2 : ¬ orderOf z ∣ 2 := by
      intro h
      have h' := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hz] at h'
      norm_num at h'
    have h0 := Nat.le_of_dvd (show 0 < 4 by decide) hd
    revert hd h2
    interval_cases orderOf z <;> decide
  have he : g z = z ↔ n % 4 = 1 := by
    rw [hg]
    conv_lhs => rhs; rw [← pow_one z]
    exact ((isOfFinOrder_iff_pow_eq_one.mpr ⟨4,by decide,qc_four z hz⟩).pow_eq_pow_iff_modEq).trans
      (by rw [ho]; rfl)
  exact if_congr he rfl rfl

end TwistedCharacter

def QCGood {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (χ : (K ≃ₐ[F] K) →* ℂˣ) (a : 𝓞 F) (t : ℂˣ) : Prop :=
  ∀ τ : F →+* ℝ, τ (a : F) < 0 → ∃ (u : K →+* ℂ) (g : K ≃ₐ[F] K),
    (∀ x, u (algebraMap F K x) = (τ x : ℂ)) ∧
    (∀ x, u (g x) = starRingEnd ℂ (u x)) ∧ χ g = t

def QCWeight : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (χ : (K ≃ₐ[F] K) →* ℂˣ)
    (t : ℂˣ), t*t = 1 →
    ∃ (d : ℕ) (w : Ideal (𝓞 F) → ℂˣ), 0 < d ∧
      (∀ P : Ideal (𝓞 K), P.IsMaximal →
        let Q := P.comap (algebraMap (𝓞 F) (𝓞 K))
        IsCoprime Q (Ideal.span {(d : 𝓞 F)}) →
        ∀ g : K ≃ₐ[F] K, (∀ x : 𝓞 K, g • x - x ^ Ideal.absNorm Q ∈ P) →
          w Q = χ g * qcEps t (Ideal.absNorm Q)) ∧
      (∀ a : 𝓞 F, a ≠ 0 → (d : 𝓞 F) ∣ a - 1 → QCGood χ a t →
        ((normalizedFactors (Ideal.span {a})).map w).prod = 1)

lemma qc_small {F : Type} [Field F] [NumberField F] {d m : ℕ} (h : m ∣ d)
    {Q : Ideal (𝓞 F)} (hc : IsCoprime Q (Ideal.span {(d : 𝓞 F)})) :
    IsCoprime Q (Ideal.span {(m : 𝓞 F)}) :=
  hc.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr
    (by rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]; exact Nat.cast_dvd_cast h))

lemma qc_avoid {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (P : Ideal (𝓞 K)) (hp : P.IsMaximal) {m : ℕ}
    (hc : IsCoprime (P.comap (algebraMap (𝓞 F) (𝓞 K))) (Ideal.span {(m : 𝓞 F)})) :
    (m : 𝓞 K) ∉ P := by
  intro hm
  let Q := P.comap (algebraMap (𝓞 F) (𝓞 K))
  have he : Ideal.span {(m : 𝓞 F)} ≤ Q := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_comap.mpr (by rwa [map_natCast])
  have ht : Q = ⊤ := (sup_eq_left.mpr he).symm.trans hc.sup_eq
  have h1 : (1 : 𝓞 F) ∈ Q := ht ▸ (by trivial)
  exact hp.ne_top (P.eq_top_iff_one.mpr (by simpa using Ideal.mem_comap.mp h1))

lemma qc_good_lift {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [IsGalois F K] [IsGalois F E] (χ : (K ≃ₐ[F] K) →* ℂˣ)
    (z : E) (hz : z^2 = -1) (t : ℂˣ) (ht : t*t = 1)
    {a : 𝓞 F} (ha : QCGood χ a t) :
    QCGood ((χ.comp (AlgEquiv.restrictNormalHom K)) * qcTwist z hz t ht) a 1 := by
  intro τ hτ
  obtain ⟨u,b,hu,hb,hχ⟩ := ha τ hτ
  obtain ⟨ξ,hξ⟩ := qc_extend (E := E) u
  have he (x : F) : ξ (algebraMap F E x) = (τ x : ℂ) := by
    rw [IsScalarTower.algebraMap_apply F K E,hξ,hu]
  obtain ⟨g,hg⟩ := qc_conjugate (F := F) ξ (fun x => by rw [he,Complex.conj_ofReal])
  refine ⟨ξ,g,he,hg,?_⟩
  have hgb : g.restrictNormal K = b := by
    refine AlgEquiv.ext fun x => u.injective ?_
    rw [hb,← hξ, g.restrictNormal_commutes K, hg,hξ]
  have hne : g z ≠ z := by
    intro h
    have hz' : (ξ z)^2 = Complex.I^2 := by rw [← map_pow,hz,map_neg,map_one,Complex.I_sq]
    have hr := hg z
    rw [h] at hr
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hz' with h' | h' <;>
      rw [h'] at hr <;> simp [Complex.conj_I] at hr <;>
      have ha := congrArg Complex.im hr <;> norm_num at ha
  change χ (g.restrictNormal K) * (if g z = z then 1 else t) = 1
  rw [hgb,hχ,if_neg hne,ht]

set_option maxHeartbeats 1000000 in
lemma qc_weight (hr : QCCharacter) : QCWeight := by
  intro F K _ _ _ _ _ _ χ t ht
  obtain ⟨E,_,_,_,_,_,_,z,hz⟩ := qc_extension F K
  let ψ : (E ≃ₐ[F] E) →* ℂˣ := (χ.comp (AlgEquiv.restrictNormalHom K)) * qcTwist z hz t ht
  obtain ⟨d,w,hd,hf,ha⟩ := hr F E ψ
  let m := (NumberField.discr K).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨d * (4*m),w,Nat.mul_pos hd (Nat.mul_pos (by decide) hm),?_,?_⟩
  · intro P hp Q hc g hg
    have hd' := qc_small (dvd_mul_right d (4*m)) hc
    have hc' := qc_small (dvd_mul_left (4*m) d) hc
    have h4 := qc_small (dvd_mul_right 4 m) hc'
    have hdis := qc_avoid P hp (qc_small (dvd_mul_left m 4) hc')
    obtain ⟨R,hR,hRP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) P
      ((RingOfIntegers.ker_algebraMap_eq_bot K E).le.trans bot_le)
    change R.comap (algebraMap (𝓞 K) (𝓞 E)) = P at hRP
    have he : R.comap (algebraMap (𝓞 F) (𝓞 E)) = Q := by
      unfold Q
      rw [← hRP]
      ext x
      simp only [Ideal.mem_comap,IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 E)]
    obtain ⟨b,hb⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (E ≃ₐ[F] E) R
    have hnorm : Ideal.absNorm (R.under (𝓞 F)) = Ideal.absNorm Q := congrArg Ideal.absNorm he
    have hb' (x : 𝓞 E) : b • x - x ^ Ideal.absNorm Q ∈ R := by rw [← hnorm]; exact hb x
    obtain ⟨_,_,hpr⟩ := qc_project (L := K) R hR Q he.symm b hb'
    rw [hRP] at hpr
    have hbg : b.restrictNormal K = g :=
      qc_unique P hp hdis _ _ (fun x => hpr x) (fun x => hg x)
    have h4' : (↑(4 : ℕ) : 𝓞 E) ∉ R := qc_avoid (F := F) R hR (by rwa [he])
    have hbz : b z = z^Ideal.absNorm Q := (qc_frob_four R h4' b (fun x => hb x) z hz).trans
      (congrArg (fun n : ℕ => z^n) hnorm)
    have hres := hf R hR
    rw [he] at hres
    rw [hres hd' b hb']
    change χ (b.restrictNormal K) * qcTwist z hz t ht b = _
    rw [hbg,qc_twist_prime hz t ht b _ hbz]
  · intro a hn hc hg
    exact ha a hn (dvd_trans (Nat.cast_dvd_cast (dvd_mul_right d (4*m))) hc)
      (qc_good_lift χ z hz t ht hg)

/-! ## Comparison of the two Euler factors -/

private lemma qc_eps_mul (n m : ℕ) (h : (n*m)%4 = 1 ∨ (n*m)%4 = 3) :
    (m%4 = 1 ∨ m%4 = 3) ∧
      qcEps (-1) (n*m) = qcEps (-1) n * qcEps (-1) m := by
  unfold qcEps
  rw [Nat.mul_mod] at h ⊢
  have hn := Nat.mod_lt n (show 0 < 4 by decide)
  have hm := Nat.mod_lt m (show 0 < 4 by decide)
  generalize n % 4 = x at *
  generalize m % 4 = y at *
  revert h
  interval_cases x <;> interval_cases y <;> norm_num

lemma qc_prod {F : Type} [Field F] [NumberField F] (w v : Ideal (𝓞 F) → ℂˣ)
    (I f : Ideal (𝓞 F)) (hi : I ≠ 0) (hc : IsCoprime I f)
    (ho : Ideal.absNorm I % 4 = 1 ∨ Ideal.absNorm I % 4 = 3)
    (hw : ∀ Q, Prime Q → IsCoprime Q f → v Q = w Q * qcEps (-1) (Ideal.absNorm Q)) :
    ((normalizedFactors I).map v).prod =
      ((normalizedFactors I).map w).prod * qcEps (-1) (Ideal.absNorm I) := by
  let t := normalizedFactors I
  have h (s : Multiset (Ideal (𝓞 F))) (hs : s ≤ t)
      (hp : Ideal.absNorm s.prod % 4 = 1 ∨ Ideal.absNorm s.prod % 4 = 3) :
      (s.map v).prod = (s.map w).prod * qcEps (-1) (Ideal.absNorm s.prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,Multiset.prod_zero,
        map_one,show qcEps (-1) 1 = 1 from if_pos rfl, mul_one]
    | cons Q s ih =>
      have hQ := Multiset.mem_of_le hs (Multiset.mem_cons_self Q s)
      have he := hw Q (prime_of_normalized_factor Q hQ)
        (hc.of_isCoprime_of_dvd_left (dvd_of_mem_normalizedFactors hQ))
      rw [Multiset.prod_cons, map_mul] at hp
      obtain ⟨h1,h2⟩ := qc_eps_mul _ _ hp
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        Multiset.prod_cons, map_mul, he, ih ((Multiset.le_cons_self s Q).trans hs) h1, h2]
      ac_rfl
  have he : t.prod = I := Ideal.prod_normalizedFactors_eq_self hi
  simpa only [he] using h t le_rfl (by rwa [he])

lemma qc_square (t : ℂˣ) (ht : t*t = 1) : t = 1 ∨ t = -1 := by
  have h : (t : ℂ)^2 = 1 := by rw [sq,← Units.val_mul, ht, Units.val_one]
  exact (sq_eq_one_iff.mp h).imp (fun e => Units.ext e) (fun e => Units.ext e)

def QCBoth : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (χ : (K ≃ₐ[F] K) →* ℂˣ),
    ∃ (d : ℕ) (w : Ideal (𝓞 F) → ℂˣ), 1 < d ∧ 4 ∣ d ∧
      (∀ P : Ideal (𝓞 K), P.IsMaximal →
        let Q := P.comap (algebraMap (𝓞 F) (𝓞 K))
        IsCoprime Q (Ideal.span {(d : 𝓞 F)}) →
        ∀ g : K ≃ₐ[F] K, (∀ x : 𝓞 K, g • x - x ^ Ideal.absNorm Q ∈ P) → w Q = χ g) ∧
      (∀ a : 𝓞 F, a ≠ 0 → (d : 𝓞 F) ∣ a - 1 → ∀ t : ℂˣ, t*t = 1 → QCGood χ a t →
        let n := Ideal.absNorm (Ideal.span {a})
        (n%4 = 1 ∨ n%4 = 3) →
        ((normalizedFactors (Ideal.span {a})).map w).prod = qcEps t n)

set_option maxHeartbeats 900000 in
lemma qc_both (hr : QCWeight) : QCBoth := by
  intro F K _ _ _ _ _ _ χ
  obtain ⟨p,w,hp,hw,ha⟩ := hr F K χ 1 (one_mul _)
  obtain ⟨q,v,hq,hv,hb⟩ := hr F K χ (-1) (by simp)
  let d := 4 * (p*q)
  have h4 : 4 ∣ d := dvd_mul_right _ _
  have hp' : p ∣ d := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hq' : q ∣ d := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd : 1 < d := lt_of_lt_of_le (by decide : 1 < 4)
    (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 4) (Nat.mul_pos hp hq)) h4)
  have h1 (n : ℕ) : qcEps 1 n = 1 := by simp [qcEps]
  refine ⟨d,w,hd,h4,?_,?_⟩
  · intro P hP Q hc g hg
    rw [hw P hP (qc_small hp' hc) g hg,h1,mul_one]
  intro a hn hc t ht hg n ho
  rcases qc_square t ht with rfl | rfl
  · rw [h1]
    exact ha a hn (dvd_trans (Nat.cast_dvd_cast hp') hc) hg
  have hgood := hb a hn (dvd_trans (Nat.cast_dvd_cast hq') hc) hg
  let I : Ideal (𝓞 F) := Ideal.span {a}
  let f : Ideal (𝓞 F) := Ideal.span {(d : 𝓞 F)}
  have hI : IsCoprime I f := by
    rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
    have hm : a ∈ I ⊔ f := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
    have ht : a-1 ∈ I ⊔ f := Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hc)
    simpa only [sub_sub_cancel] using (I ⊔ f).sub_mem hm ht
  have hne : I ≠ 0 := fun h => hn (Ideal.span_singleton_eq_bot.mp h)
  have he := qc_prod w v I f hne hI ho (by
    intro Q hQ hi
    obtain ⟨P,g,hP,rfl,hg⟩ := qc_lift F K Q ((Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero)
    rw [hw P hP (qc_small hp' hi) g hg,hv P hP (qc_small hq' hi) g hg,h1,mul_one])
  have hinv : qcEps (-1) n * qcEps (-1) n = 1 := by unfold qcEps; split <;> simp
  exact mul_right_cancel ((he.symm.trans hgood).trans hinv.symm)

/-! ## The given action and the quadratic embeddings -/

lemma qc_action (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (G : Type) [Group G] [Finite G] (θ : G →* (L ≃ₐ[ℚ] L))
    (hi : Function.Injective θ)
    (h : ∀ x : L, (∃ y : F, algebraMap F L y = x) ↔ ∀ g, θ g x = x) :
    IsGalois F L ∧ ∃ e : G ≃* (L ≃ₐ[F] L), ∀ (g : G) (x : L), e g x = θ g x := by
  letI : MulSemiringAction G L := MulSemiringAction.compHom L θ
  have hfix (g : G) (a : F) : θ g (algebraMap F L a) = algebraMap F L a :=
    (h _).mp ⟨a, rfl⟩ g
  letI : IsGaloisGroup G F L := by
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro g g' he
      exact hi (AlgEquiv.ext he)
    · intro g a x
      change θ g (a • x) = a • θ g x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hfix]
    · intro x hx
      exact (h x).mpr hx
  exact ⟨IsGaloisGroup.isGalois G F L, IsGaloisGroup.mulEquivAlgEquiv G F L,
    fun _ _ => rfl⟩

private lemma qc_quad_pair (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) :
    F.subtype.toRatAlgHom ≠ F.subtype.toRatAlgHom.comp σ.toAlgHom ∧
      (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) =
        {F.subtype.toRatAlgHom, F.subtype.toRatAlgHom.comp σ.toAlgHom} := by
  have hne : F.subtype.toRatAlgHom ≠ F.subtype.toRatAlgHom.comp σ.toAlgHom := by
    intro he
    apply hs
    apply AlgEquiv.ext
    intro x
    apply F.subtype_injective
    exact DFunLike.congr_fun he.symm x
  refine ⟨hne, (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm⟩
  exact le_of_eq (by rw [Finset.card_univ, AlgHom.card, h2, Finset.card_pair hne])

lemma qc_quad_norm (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (x : 𝓞 F) :
    (Algebra.norm ℤ x : ℂ) = ((x : F) : ℂ) * (σ (x : F) : ℂ) := by
  obtain ⟨hne, hpair⟩ := qc_quad_pair F σ h2 hs
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  rw [← Algebra.coe_norm_int, map_intCast, hpair, Finset.prod_pair hne] at hn
  exact hn

lemma qc_quad_emb (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ : F →+* ℂ) :
    (∀ x : F, τ x = (x : ℂ)) ∨ ∀ x : F, τ x = (σ x : ℂ) := by
  have ht := Finset.mem_univ τ.toRatAlgHom
  rw [(qc_quad_pair F σ h2 hs).2, Finset.mem_insert, Finset.mem_singleton] at ht
  exact ht.imp (fun h x => DFunLike.congr_fun h x) (fun h x => DFunLike.congr_fun h x)

lemma qc_quad_cong (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (x : 𝓞 F) (hx : (4 : 𝓞 F) ∣ x - 1) :
    (Algebra.norm ℤ x) % 4 = 1 := by
  have he : (↑(Algebra.norm ℤ x) : 𝓞 F) = x * (σ • x) := by
    apply RingOfIntegers.ext
    apply F.subtype_injective
    change F.subtype (↑(Algebra.norm ℤ x) : F) = _
    rw [map_intCast]
    exact qc_quad_norm F σ h2 hs x
  let f := Ideal.span {(4 : ℤ)}
  let g := f.map (algebraMap ℤ (𝓞 F))
  have h4 : g = Ideal.span {(4 : 𝓞 F)} := by
    unfold g f
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have ht : Algebra.norm ℤ x - 1 ∈ f := by
    rw [← f.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 F),Ideal.mem_comap, map_sub, map_one]
    change (↑(Algebra.norm ℤ x) : 𝓞 F) - 1 ∈ g
    have hu : x - 1 ∈ g := by rw [h4,Ideal.mem_span_singleton]; exact hx
    have hv : σ • x - 1 ∈ g := by
      rw [h4,Ideal.mem_span_singleton]
      let φ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
      have h := map_dvd φ hx
      rw [map_ofNat,map_sub,map_one] at h
      exact h
    rw [he,← Ideal.Quotient.mk_eq_one_iff_sub_mem,map_mul,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hu,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hv,one_mul]
  have hd : (4 : ℤ) ∣ Algebra.norm ℤ x - 1 := Ideal.mem_span_singleton.mp ht
  omega

lemma qc_quad_mod (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (x : 𝓞 F) (hx : (4 : 𝓞 F) ∣ x - 1) :
    let n := Ideal.absNorm (Ideal.span {x})
    (n%4 = 1 ∨ n%4 = 3) ∧ (Algebra.norm ℤ x < 0 → n%4 = 3) := by
  dsimp only
  rw [Ideal.absNorm_span_singleton]
  have h := qc_quad_cong F σ h2 hs x hx
  omega

lemma qc_imaginary (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1)
    (h : ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) (ρ : F →+* ℝ) : False := by
  obtain ⟨x,hx⟩ := h
  apply hx
  rcases qc_quad_emb F σ h2 hs (Complex.ofRealHom.comp ρ) with ha | ha
  · rw [← ha x]
    exact Complex.conj_ofReal _
  · obtain ⟨y,rfl⟩ := σ.surjective x
    rw [← ha y]
    exact Complex.conj_ofReal _

lemma qc_real_places (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1)
    (h : ∀ x : F, starRingEnd ℂ (x : ℂ) = (x : ℂ)) :
    ∃ τ υ : F →+* ℝ, τ ≠ υ ∧ (∀ x : F, (τ x : ℂ) = (x : ℂ)) ∧
      (∀ x : F, (υ x : ℂ) = (σ x : ℂ)) ∧ ∀ ρ : F →+* ℝ, ρ = τ ∨ ρ = υ := by
  let τ : F →+* ℝ :=
    { toFun := fun x => (x : ℂ).re
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => by
        change ((x : ℂ) * (y : ℂ)).re = _
        rw [Complex.mul_re,Complex.conj_eq_iff_im.mp (h x), zero_mul, sub_zero] }
  let υ := τ.comp σ.toRingEquiv.toRingHom
  have ht (x : F) : (τ x : ℂ) = (x : ℂ) := Complex.conj_eq_iff_re.mp (h x)
  have hu (x : F) : (υ x : ℂ) = (σ x : ℂ) := ht (σ x)
  refine ⟨τ,υ,?_,ht,hu,fun ρ => ?_⟩
  · intro he
    exact hs (AlgEquiv.ext fun x => F.subtype_injective ((hu x).symm.trans (by rw [← he,ht]; rfl)))
  · rcases qc_quad_emb F σ h2 hs (Complex.ofRealHom.comp ρ) with hi | hi
    · exact Or.inl (RingHom.ext fun x => Complex.ofReal_injective ((hi x).trans (ht x).symm))
    · exact Or.inr (RingHom.ext fun x => Complex.ofReal_injective ((hi x).trans (hu x).symm))

lemma qc_real_norm (F : Subfield ℂ) [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (h2 : Module.finrank ℚ F = 2) (hs : σ ≠ 1) (τ υ : F →+* ℝ)
    (ht : ∀ x : F, (τ x : ℂ) = (x : ℂ)) (hu : ∀ x : F, (υ x : ℂ) = (σ x : ℂ))
    (x : 𝓞 F) : (Algebra.norm ℤ x : ℝ) = τ x * υ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast,Complex.ofReal_mul,ht,hu]
  exact qc_quad_norm F σ h2 hs x

/-! ## Recovering the two signs -/

private lemma qc_ne {F : Type} [Field F] [NumberField F] (τ : F →+* ℝ)
    {x : 𝓞 F} (hx : x ≠ 0) : τ (x : F) ≠ 0 :=
  (map_ne_zero_iff τ τ.injective).mpr (fun e => hx (RingOfIntegers.ext e))

lemma qc_pattern {F : Type} [Field F] [NumberField F] (d : ℕ) (hd : 1 < d)
    (w : Ideal (𝓞 F) → ℂˣ) (τ υ : F →+* ℝ) (hne : τ ≠ υ)
    (a b : ℂˣ) (hb : b*b = 1)
    (h : ∀ x : 𝓞 F, x ≠ 0 → (d : 𝓞 F) ∣ x - 1 →
      let y := ((normalizedFactors (Ideal.span {x})).map w).prod
      (0 < τ x → 0 < υ x → y = 1) ∧ (τ x < 0 → 0 < υ x → y = a) ∧ (0 < τ x → υ x < 0 → y = b))
    (x : 𝓞 F) (hx : x ≠ 0) (hc : (d : 𝓞 F) ∣ x - 1) :
    ((normalizedFactors (Ideal.span {x})).map w).prod =
      (if 0 < τ x then 1 else a) * (if 0 < υ x then 1 else b) := by
  obtain ⟨h1,h2,h3⟩ := h x hx hc
  rcases (qc_ne τ hx).lt_or_gt with ht | ht
  · rw [if_neg (not_lt.mpr ht.le)]
    rcases (qc_ne υ hx).lt_or_gt with hu | hu
    · rw [if_neg (not_lt.mpr hu.le)]
      obtain ⟨y,hy,hyc,hy'⟩ := lb_approx F d hd (fun ρ => ρ = τ)
      have hv : 0 < τ y := (hy' τ).mpr rfl
      have hw : υ y < 0 := lt_of_le_of_ne (not_lt.mp (mt (hy' υ).mp (Ne.symm hne))) (qc_ne υ hy)
      have hcy : (d : 𝓞 F) ∣ y - 1 := Ideal.mem_span_singleton.mp hyc
      have hxy : (d : 𝓞 F) ∣ x*y - 1 := by
        rw [show x*y - 1 = x*(y-1) + (x-1) by ring]
        exact dvd_add (dvd_mul_of_dvd_right hcy x) hc
      have hxy' := (h (x*y) (mul_ne_zero hx hy) hxy).2.1
        (by change τ ((x : F)*(y : F)) < 0; rw [map_mul]; exact mul_neg_of_neg_of_pos ht hv)
        (by change 0 < υ ((x : F)*(y : F)); rw [map_mul]; exact mul_pos_of_neg_of_neg hu hw)
      have hi : Ideal.span {x} ≠ 0 := fun e => hx (Ideal.span_singleton_eq_bot.mp e)
      have hj : Ideal.span {y} ≠ 0 := fun e => hy (Ideal.span_singleton_eq_bot.mp e)
      rw [← Ideal.span_singleton_mul_span_singleton,normalizedFactors_mul hi hj,
        Multiset.map_add,Multiset.prod_add,(h y hy hcy).2.2 hv hw] at hxy'
      exact mul_right_cancel (hxy'.trans (by rw [mul_assoc,hb,mul_one]))
    · rw [if_pos hu,mul_one]
      exact h2 ht hu
  · rw [if_pos ht,one_mul]
    rcases (qc_ne υ hx).lt_or_gt with hu | hu
    · rw [if_neg (not_lt.mpr hu.le)]
      exact h3 ht hu
    · rw [if_pos hu]
      exact h1 ht hu

private lemma qc_involution {K : Type} [Field K] [NumberField K] (u : K →+* ℂ)
    {G : Subgroup ℂˣ} {θ : G →* (K ≃ₐ[ℚ] K)} (hi : Function.Injective θ)
    (a : G) (ha : ∀ x, u (θ a x) = starRingEnd ℂ (u x)) : a.1 * a.1 = 1 := by
  have he : a*a = 1 := by
    apply hi
    rw [map_mul,map_one]
    apply AlgEquiv.ext
    intro x
    apply u.injective
    rw [AlgEquiv.mul_apply,ha,ha,AlgEquiv.one_apply]
    simp
  exact congrArg Subtype.val he

set_option maxHeartbeats 1500000 in
theorem qc_final (hr : QCBoth) : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro F _ σ h2 hs K _ _ ι u v G _ θ hi hu hv hfix
  letI : Algebra F K := ι.toAlgebra
  obtain ⟨hgal,e,he⟩ := qc_action F K G θ hi hfix
  letI : IsGalois F K := hgal
  let χ : (K ≃ₐ[F] K) →* ℂˣ := G.subtype.comp e.symm.toMonoidHom
  have hχ (a : G) : χ (e a) = a.1 := congrArg Subtype.val (e.symm_apply_apply a)
  obtain ⟨d,w,hd,h4,hprime,hp⟩ := hr F K χ
  refine ⟨d,w,lt_trans Nat.zero_lt_one hd,?_,?_⟩
  · intro P hP Q hc g hg
    refine (hprime P hP hc (e g) ?_).trans (hχ g)
    intro x
    have hx : e g • x = θ g • x := RingOfIntegers.ext (he g x)
    rw [hx]
    exact hg x
  intro x hn hc y
  have hmod (a : 𝓞 F) (ha : (d : 𝓞 F) ∣ a - 1) :=
    qc_quad_mod F σ h2 hs a (dvd_trans (by simpa only [Nat.cast_ofNat] using (Nat.cast_dvd_cast (α := 𝓞 F) h4)) ha)
  constructor
  · intro him
    have hg : QCGood χ x 1 := fun ρ _ => (qc_imaginary F σ h2 hs him ρ).elim
    exact (hp x hn hc 1 (one_mul _) hg (hmod x hc).1).trans (by simp [qcEps])
  intro a b ha hb
  have hiF (r : F) : starRingEnd ℂ (r : ℂ) = (r : ℂ) := by
    have h0 : θ a (ι r) = ι r := (hfix _).mp ⟨r,rfl⟩ a
    have h := ha (ι r)
    rw [h0,hu] at h
    exact h.symm
  obtain ⟨τ,υ,hne,ht,hv',hall⟩ := qc_real_places F σ h2 hs hiF
  have hτ (r : F) : (r : ℂ).re = τ r := by rw [← ht, Complex.ofReal_re]
  have hυ (r : F) : (σ r : ℂ).re = υ r := by rw [← hv', Complex.ofReal_re]
  have ia := qc_involution u hi a ha
  have ib := qc_involution v hi b hb
  rw [hτ,hυ]
  refine qc_pattern d hd w τ υ hne a.1 b.1 ib ?_ x hn hc
  intro r hr hrc z
  obtain ⟨hodd,hneg⟩ := hmod r hrc
  have hminus (h : τ r * υ r < 0) : Ideal.absNorm (Ideal.span {r}) % 4 = 3 := by
    apply hneg
    rw [← qc_real_norm F σ h2 hs τ υ ht hv'] at h
    exact_mod_cast h
  refine ⟨?_,?_,?_⟩
  · intro h k
    have hg : QCGood χ r 1 := by
      intro ρ hρ
      rcases hall ρ with rfl | rfl
      · exact (not_lt.mpr h.le hρ).elim
      · exact (not_lt.mpr k.le hρ).elim
    exact (hp r hr hrc 1 (one_mul _) hg hodd).trans (by simp [qcEps])
  · intro h k
    have hg : QCGood χ r a.1 := by
      intro ρ hρ
      rcases hall ρ with rfl | rfl
      · exact ⟨u,e a,fun y => (hu y).trans (ht y).symm,
          fun y => by rw [he]; exact ha y,hχ a⟩
      · exact (not_lt.mpr k.le hρ).elim
    exact (hp r hr hrc a.1 ia hg hodd).trans
      (if_neg (by rw [hminus (mul_neg_of_neg_of_pos h k)]; decide))
  · intro h k
    have hg : QCGood χ r b.1 := by
      intro ρ hρ
      rcases hall ρ with rfl | rfl
      · exact (not_lt.mpr h.le hρ).elim
      · exact ⟨v,e b,fun y => (hv y).trans (hv' y).symm,
          fun y => by rw [he]; exact hb y,hχ b⟩
    exact (hp r hr hrc b.1 ib hg hodd).trans
      (if_neg (by rw [hminus (mul_neg_of_pos_of_neg h k)]; decide))

theorem completed : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  qc_final (qc_both (qc_weight (qc_character (qc_rec
    (qc_upper (ub_analytic Smoothing.ms_continuation hecke_euler_product)) qc_witness))))

end

end QuadraticReciprocityLaw

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := QuadraticReciprocityLaw.completed
