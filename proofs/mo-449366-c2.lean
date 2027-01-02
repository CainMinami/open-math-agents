import OMAStatements.S_mo_449366_c2
import Mathlib

namespace OMA.S_mo_449366_c2

open MeasureTheory
open scoped ContDiff ENNReal

private noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

private lemma gauss_contDiff : ContDiff ℝ ∞ gauss := by
  unfold gauss
  exact Real.contDiff_exp.comp (contDiff_id.pow 2).neg

private lemma hasDerivAt_neg_sq (x : ℝ) : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x ^ (2 - 1))) x := (hasDerivAt_pow 2 x).fun_neg
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1

private lemma gauss_deriv1 (x : ℝ) : deriv gauss x = (-2 * x) * Real.exp (-(x ^ 2)) := by
  have h2 : HasDerivAt gauss (Real.exp (-(x ^ 2)) * (-2 * x)) x :=
    (Real.hasDerivAt_exp (-(x ^ 2))).comp x (hasDerivAt_neg_sq x)
  rw [h2.deriv]
  ring

private lemma gauss_deriv2 (x : ℝ) :
    deriv (deriv gauss) x = (4 * x ^ 2 - 2) * Real.exp (-(x ^ 2)) := by
  have heq : deriv gauss = fun y : ℝ => (-2 * y) * Real.exp (-(y ^ 2)) := funext gauss_deriv1
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2))) (Real.exp (-(x ^ 2)) * (-2 * x)) x :=
    (hasDerivAt_neg_sq x).exp
  have hprod : HasDerivAt (fun y : ℝ => (-2 * y) * Real.exp (-(y ^ 2)))
      ((-2) * Real.exp (-(x ^ 2)) + (-2 * x) * (Real.exp (-(x ^ 2)) * (-2 * x))) x :=
    hlin.fun_mul hexp
  rw [hprod.deriv]
  ring

private lemma D_gauss_0 (x : ℝ) : D gauss 0 x = Real.exp (-(x ^ 2)) := by
  unfold D
  rw [norm_iteratedFDeriv_zero]
  simp [gauss, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma D_gauss_1 (x : ℝ) : D gauss 1 x = |(-2 * x) * Real.exp (-(x ^ 2))| := by
  unfold D
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (f := gauss) (n := 1) (x := x),
    iteratedDeriv_one, gauss_deriv1, Real.norm_eq_abs]

private lemma D_gauss_2 (x : ℝ) : D gauss 2 x = |(4 * x ^ 2 - 2) * Real.exp (-(x ^ 2))| := by
  unfold D
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (f := gauss) (n := 2) (x := x),
    iteratedDeriv_succ, iteratedDeriv_one, gauss_deriv2, Real.norm_eq_abs]

private lemma integrable_exp_neg_abs_mul (k : ℝ) (hk : 0 < k) :
    Integrable (fun x : ℝ => Real.exp (-(k * |x|))) volume := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-(k * |x|))) (Set.Ioi 0) volume := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp ((-k) * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h0.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]; ring_nf
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-(k * |x|))) (Set.Iic 0) volume := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp (k * x)) (Set.Iic 0) volume :=
      integrableOn_exp_mul_Iic hk 0
    refine h0.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  have hunion : (Set.Iic (0 : ℝ)) ∪ (Set.Ioi 0) = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hunion]
  exact hneg.union hpos

private lemma memLp_of_exp_bound {g : ℝ → ℝ} (hmeas : AEStronglyMeasurable g volume)
    {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hb : ∀ x : ℝ, ‖g x‖ ≤ C * Real.exp (-(k * |x|)))
    {q : ℝ} (hq : 1 ≤ q) : MemLp g (ENNReal.ofReal q) volume := by
  have hqpos : 0 < q := by linarith
  have hne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hqpos).ne'
  have hne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm hne0 hne_top, ENNReal.toReal_ofReal hqpos.le]
  have hdom : Integrable (fun x : ℝ => C ^ q * Real.exp (-(q * k * |x|))) volume :=
    (integrable_exp_neg_abs_mul (q * k) (by positivity)).const_mul _
  have hlt_top : ∫⁻ x : ℝ, ‖g x‖ₑ ^ q ∂volume < ⊤ := by
    calc ∫⁻ x : ℝ, ‖g x‖ₑ ^ q ∂volume
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal (C ^ q * Real.exp (-(q * k * |x|))) ∂volume := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqpos.le]
          apply ENNReal.ofReal_le_ofReal
          calc ‖g x‖ ^ q
              ≤ (C * Real.exp (-(k * |x|))) ^ q :=
                Real.rpow_le_rpow (norm_nonneg _) (hb x) hqpos.le
            _ = C ^ q * (Real.exp (-(k * |x|))) ^ q :=
                Real.mul_rpow hC (Real.exp_pos _).le
            _ = C ^ q * Real.exp (-(q * k * |x|)) := by rw [← Real.exp_mul]; ring_nf
      _ < ⊤ := by
          have := hdom.hasFiniteIntegral
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)] at this
          exact this
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt_top.ne

private lemma poly_exp_bound' (x : ℝ) : (1 + |x| + x ^ 2) * Real.exp (-(x ^ 2)) ≤ 57 * Real.exp (-(|x| / 2)) := by
  have : 1 + |x| + x ^ 2 ≤ 19 * Real.exp (|x| / 2) := by
    have h0 : 0 ≤ |x| := abs_nonneg x
    have ha : (1 : ℝ) ≤ Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
    have hb : |x| ≤ 2 * Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
    have hc : |x| / 4 ≤ Real.exp (|x| / 4) := by linarith [Real.add_one_le_exp (|x| / 4)]
    have hsq : x ^ 2 ≤ 16 * Real.exp (|x| / 2) := by
      have : (|x| / 4) ^ 2 ≤ (Real.exp (|x| / 4)) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at this
      have he : (2 : ℕ) * (|x| / 4) = |x| / 2 := by ring
      rw [he] at this
      nlinarith [sq_abs x]
    linarith
  have h2 : |x| - x ^ 2 ≤ (1 : ℝ) := by nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have he2 : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc (1 + |x| + x ^ 2) * Real.exp (-(x ^ 2))
      ≤ (19 * Real.exp (|x| / 2)) * Real.exp (-(x ^ 2)) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = 19 * Real.exp (|x| / 2 - x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ = 19 * Real.exp (|x| - x ^ 2) * Real.exp (-(|x| / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 19 * 3 * Real.exp (-(|x| / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h2).trans he2) (by norm_num)
    _ = 57 * Real.exp (-(|x| / 2)) := by ring

private lemma D_gauss_continuous (k : ℕ) (hk : k ≤ 2) : Continuous (D gauss k) := by
  interval_cases k
  · have : D gauss 0 = fun x => Real.exp (-(x ^ 2)) := funext D_gauss_0
    rw [this]; fun_prop
  · have : D gauss 1 = fun x => |(-2 * x) * Real.exp (-(x ^ 2))| := funext D_gauss_1
    rw [this]; fun_prop
  · have : D gauss 2 = fun x => |(4 * x ^ 2 - 2) * Real.exp (-(x ^ 2))| := funext D_gauss_2
    rw [this]; fun_prop

private lemma D_gauss_memLp_and_pos (k : ℕ) (hk : k ≤ 2) (q : ℝ) (hq : 1 ≤ q)
    (c : ENNReal) (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    MemLp (D gauss k) (ENNReal.ofReal q) (c • (volume : Measure ℝ)) ∧
    0 < lpNorm (D gauss k) (ENNReal.ofReal q) (c • (volume : Measure ℝ)) := by
  have hmeas : Continuous (D gauss k) := D_gauss_continuous k hk
  have hbound : ∀ x : ℝ, ‖D gauss k x‖ ≤ 228 * Real.exp (-(1 / 2 * |x|)) := by
    intro x
    have hp := poly_exp_bound' x
    have hexp_pos : 0 < Real.exp (-(x ^ 2)) := Real.exp_pos _
    have hnonneg : 0 ≤ D gauss k x := by unfold D; exact norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have h1 : D gauss k x ≤ 4 * (1 + |x| + x ^ 2) * Real.exp (-(x ^ 2)) := by
      interval_cases k
      · rw [D_gauss_0]
        nlinarith [abs_nonneg x, sq_nonneg x]
      · rw [D_gauss_1, abs_mul, abs_of_pos hexp_pos, abs_mul]
        have : |-2| = (2 : ℝ) := by norm_num
        rw [this]
        nlinarith [abs_nonneg x, sq_nonneg x]
      · rw [D_gauss_2, abs_mul, abs_of_pos hexp_pos]
        have : |4 * x ^ 2 - 2| ≤ 4 * x ^ 2 + 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
        nlinarith [abs_nonneg x, sq_nonneg x]
    have h2 : 1 / 2 * |x| = |x| / 2 := by ring
    rw [h2]
    linarith
  have hmem_vol : MemLp (D gauss k) (ENNReal.ofReal q) volume :=
    memLp_of_exp_bound hmeas.aestronglyMeasurable (by norm_num) (by norm_num) hbound hq
  have hmem : MemLp (D gauss k) (ENNReal.ofReal q) (c • (volume : Measure ℝ)) :=
    hmem_vol.smul_measure hc_top
  refine ⟨hmem, ?_⟩
  unfold lpNorm
  rw [if_pos hmem.aestronglyMeasurable]
  refine ENNReal.toReal_pos ?_ hmem.eLpNorm_lt_top.ne
  intro hzero
  have hae : D gauss k =ᵐ[c • (volume : Measure ℝ)] 0 :=
    (eLpNorm_eq_zero_iff hmem.aestronglyMeasurable (ENNReal.ofReal_pos.mpr (by linarith)).ne').mp hzero
  have hne0 : ∃ x0 : ℝ, D gauss k x0 ≠ 0 := by
    interval_cases k
    · exact ⟨0, by rw [D_gauss_0]; exact (Real.exp_pos _).ne'⟩
    · exact ⟨1, by rw [D_gauss_1]; simp [ne_of_gt (Real.exp_pos _)]⟩
    · exact ⟨0, by rw [D_gauss_2]; simp [ne_of_gt (Real.exp_pos _)]⟩
  rcases hne0 with ⟨x0, hx0⟩
  have hopen : IsOpen {x : ℝ | D gauss k x ≠ 0} := isOpen_ne.preimage hmeas
  have hpos_vol : 0 < volume {x : ℝ | D gauss k x ≠ 0} := hopen.measure_pos volume ⟨x0, hx0⟩
  have hpos_smul : 0 < (c • (volume : Measure ℝ)) {x : ℝ | D gauss k x ≠ 0} := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hc0 hpos_vol.ne'
  have hzero_smul : (c • (volume : Measure ℝ)) {x : ℝ | D gauss k x ≠ 0} = 0 := hae
  exact hpos_smul.ne' hzero_smul

private lemma lpNorm_smul_real {g : ℝ → ℝ} (hmeas : Continuous g) {q : ℝ} (hq : 0 < q)
    {c : ℝ} (hc : 0 < c) :
    lpNorm g (ENNReal.ofReal q) (ENNReal.ofReal c • (volume : Measure ℝ)) =
      c ^ (1 / q) * lpNorm g (ENNReal.ofReal q) volume := by
  unfold lpNorm
  rw [if_pos hmeas.aestronglyMeasurable, if_pos hmeas.aestronglyMeasurable]
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne']
  rw [smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le]
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hq.le]

private lemma apply_profile {a : ℝ → ℝ} (h : JensenProfile a) {c : ℝ} (hc : 0 < c) :
    ∃ (s : Set ℝ) (F : ℝ → ℝ),
      a 1 ∈ s ∧ a 2 - 1 ∈ s ∧ a 1 - 2 ∈ s ∧
      (∀ t ∈ s, 0 < F t) ∧ ConvexOn ℝ s (fun t => Real.log (F t)) ∧
      F (a 1) = c * lpNorm (D gauss 0) (ENNReal.ofReal 1) volume ∧
      F (a 2 - 1) = c ^ (1 / 2 : ℝ) * lpNorm (D gauss 1) (ENNReal.ofReal 2) volume ∧
      F (a 1 - 2) = c * lpNorm (D gauss 2) (ENNReal.ofReal 1) volume := by
  set μ : Measure ℝ := ENNReal.ofReal c • (volume : Measure ℝ)
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume hc0 hc_top
  have h0 := D_gauss_memLp_and_pos 0 (by omega) 1 (by norm_num) (ENNReal.ofReal c) hc0 hc_top
  have h1 := D_gauss_memLp_and_pos 1 (by omega) 2 (by norm_num) (ENNReal.ofReal c) hc0 hc_top
  have h2 := D_gauss_memLp_and_pos 2 (by omega) 1 (by norm_num) (ENNReal.ofReal c) hc0 hc_top
  have hres := h ℝ μ gauss 1 2 1 2 1 (3 / 4)
    (by simp) gauss_contDiff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp; norm_num)
    h0.1 h1.1 h2.1 h0.2 h1.2 h2.2
  simp only [Module.finrank_self, Nat.cast_one, Nat.cast_ofNat, div_one] at hres
  rcases hres with ⟨s, F, hs0, hs1, hs2, hFpos, hconv, hF0, hF1, hF2⟩
  refine ⟨s, F, hs0, hs1, hs2, hFpos, hconv, ?_, ?_, ?_⟩
  · rw [hF0, lpNorm_smul_real (D_gauss_continuous 0 (by omega)) (by norm_num) hc]
    simp
  · rw [hF1, lpNorm_smul_real (D_gauss_continuous 1 (by omega)) (by norm_num) hc]
  · rw [hF2, lpNorm_smul_real (D_gauss_continuous 2 (by omega)) (by norm_num) hc]
    simp

private theorem disproof_main : ¬ (type_of% @main) := by
  intro h
  have hN_pos : ∀ k ≤ 2, ∀ q : ℝ, 1 ≤ q → 0 < lpNorm (D gauss k) (ENNReal.ofReal q) volume := by
    intro k hk q hq
    have := (D_gauss_memLp_and_pos k hk q hq 1 one_ne_zero ENNReal.one_ne_top).2
    simpa using this
  let N0 : ℝ := lpNorm (D gauss 0) (ENNReal.ofReal 1) volume
  let N1 : ℝ := lpNorm (D gauss 1) (ENNReal.ofReal 2) volume
  let N2 : ℝ := lpNorm (D gauss 2) (ENNReal.ofReal 1) volume
  have hN0 : 0 < N0 := hN_pos 0 (by omega) 1 (by norm_num)
  have hN1 : 0 < N1 := hN_pos 1 (by omega) 2 (by norm_num)
  have hN2 : 0 < N2 := hN_pos 2 (by omega) 1 (by norm_num)
  rcases h with hid | hinv
  · rcases apply_profile hid (c := 1) (by norm_num) with ⟨s1, F1, _, _, _, _, _, ha1, hb1, _⟩
    have h1a : F1 1 = N0 := by dsimp [id] at ha1; rw [one_mul] at ha1; exact ha1
    have h1b : F1 1 = N1 := by
      dsimp [id] at hb1
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, one_mul] at hb1
      exact hb1
    have heq1 : N0 = N1 := h1a.symm.trans h1b
    rcases apply_profile hid (c := 4) (by norm_num) with ⟨s4, F4, _, _, _, _, _, ha4, hb4, _⟩
    have h4a : F4 1 = 4 * N0 := by dsimp [id] at ha4; exact ha4
    have h4b : F4 1 = 2 * N1 := by
      dsimp [id] at hb4
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at hb4
      have hsq4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hsq4] at hb4
      exact hb4
    linarith
  · let K : ℝ := N0 ^ (1 / 4 : ℝ) * N2 ^ (3 / 4 : ℝ)
    have hK : 0 < K := by positivity
    let c : ℝ := (N1 / (2 * K)) ^ 2
    have hc : 0 < c := by positivity
    rcases apply_profile hinv hc with ⟨s, F, hs0, _, hs2, _, hconv, hF0, hF1, hF2⟩
    have hlog := hconv.2 hs0 hs2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num)
    have hmid : (1 / 4 : ℝ) • ((1 : ℝ) / 1) + (3 / 4 : ℝ) • ((1 : ℝ) / 1 - 2) = (1 : ℝ) / 2 - 1 := by
      simp [smul_eq_mul]; norm_num
    rw [hmid] at hlog
    dsimp only [smul_eq_mul] at hlog
    rw [hF0, hF1, hF2] at hlog
    have hcsqrt : c ^ (1 / 2 : ℝ) = N1 / (2 * K) := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity), Real.exp_add,
      show (1 / 4 : ℝ) * Real.log (c * N0) = Real.log (c * N0) * (1 / 4) by ring,
      show (3 / 4 : ℝ) * Real.log (c * N2) = Real.log (c * N2) * (3 / 4) by ring,
      Real.exp_mul, Real.exp_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    have hrhs : (c * N0) ^ (1 / 4 : ℝ) * (c * N2) ^ (3 / 4 : ℝ) = c * K := by
      rw [Real.mul_rpow hc.le hN0.le, Real.mul_rpow hc.le hN2.le]
      calc c ^ (1 / 4 : ℝ) * N0 ^ (1 / 4 : ℝ) * (c ^ (3 / 4 : ℝ) * N2 ^ (3 / 4 : ℝ))
          = (c ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ)) * (N0 ^ (1 / 4 : ℝ) * N2 ^ (3 / 4 : ℝ)) := by ring
        _ = c ^ ((1 / 4 : ℝ) + (3 / 4 : ℝ)) * K := by rw [← Real.rpow_add hc]
        _ = c * K := by norm_num
    rw [hrhs, hcsqrt] at hexp
    have hc_eq : c * K = (N1 / (2 * K)) * (N1 / 2) := by
      dsimp [c]; field_simp
    have hN1_le : N1 ≤ N1 / 2 := by
      have hpos_fac : 0 < N1 / (2 * K) := by positivity
      rw [hc_eq] at hexp
      exact le_of_mul_le_mul_left hexp hpos_fac
    linarith

end OMA.S_mo_449366_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449366_c2.main) :=
  OMA.S_mo_449366_c2.disproof_main
