import OMAStatements.S_mo_153004_c2

open MeasureTheory Set OMA.S_mo_153004_c2
open scoped RealInnerProductSpace

noncomputable section
namespace HalfPlane153004

def H : Set ℂ := {z | 0 < z.re}
def mirror (x : ℂ) : ℂ := ⟨-x.re, x.im⟩
def phi (x z : ℂ) := fundamental (mirror x) z

lemma op : IsOpen H := isOpen_lt continuous_const Complex.continuous_re

lemma cl {z : ℂ} (hz : z ∈ closure H) : 0 ≤ z.re :=
  closure_minimal (s := H) (t := {w : ℂ | 0 ≤ w.re})
    (fun w h => (show 0 < w.re from h).le) (isClosed_le continuous_const Complex.continuous_re) hz

lemma bd {z : ℂ} (hz : z ∈ frontier H) : z.re = 0 := by
  rw [op.frontier_eq] at hz
  exact le_antisymm (le_of_not_gt hz.2) (cl hz.1)

lemma origin : (0 : ℂ) ∈ frontier H := by
  rw [op.frontier_eq]
  refine ⟨Metric.mem_closure_iff.mpr ?_, by simp [H]⟩
  intro ε h
  refine ⟨↑(ε/2 : ℝ), by simpa [H] using half_pos h, ?_⟩
  rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h)]
  linarith

lemma smooth : SmoothDomain H (fun _ => -1) := by
  refine ⟨op, ?_, ?_⟩
  · exact (convex_halfSpace_gt Complex.reCLM.isLinear 0).isConnected
      ⟨1, by simp⟩
  intro y hy
  refine ⟨by simp, ⇑(-Complex.reCLM), (-Complex.reCLM).contDiff.contDiffAt,
    by simp [bd hy], ?_, ?_⟩
  · intro v
    rw [(-Complex.reCLM).hasFDerivAt.fderiv]
    simp [Complex.inner]
  · exact Filter.Eventually.of_forall fun z => by simp [H]

lemma fund (x z : ℂ) :
    fundamental x z = -(2 * Real.pi)⁻¹ * Real.log ‖z - x‖ := by
  simp [fundamental]

lemma corr : Correction H phi := by
  intro x hx
  change 0 < x.re at hx
  have nz : ∀ z ∈ closure H, z - mirror x ≠ 0 := by
    intro z hz h
    have := cl hz
    rw [sub_eq_zero.mp h] at this
    change 0 ≤ -x.re at this
    linarith
  have eq : phi x = fun z => -(2 * Real.pi)⁻¹ * Real.log ‖z - mirror x‖ := funext (fund (mirror x))
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun w => w - mirror x) z := by fun_prop
    exact (ha.harmonicAt_log_norm (nz z (subset_closure hz))).const_smul (c := -(2 * Real.pi)⁻¹)
  · exact (continuousOn_const (c := -(2 * Real.pi)⁻¹)).mul (ContinuousOn.log (by fun_prop)
      (fun z hz => norm_ne_zero_iff.mpr (nz z hz)))
  · intro z hz
    simp [fund, Complex.norm_eq_sqrt_sq_add_sq, mirror, bd hz]

lemma dFund (x : ℂ) (hx : x.re ≠ 0) :
    HasDerivAt (fun t : ℝ => fundamental x (t : ℂ))
      (x.re / (2 * Real.pi * (x.re^2 + x.im^2))) 0 := by
  have hn : (0 - x.re)^2 + x.im^2 ≠ 0 := by
    rw [zero_sub, neg_sq]
    positivity
  have h := ((((hasDerivAt_id' (0 : ℝ)).sub_const x.re).pow 2).add_const
    (x.im^2)).log hn
  simp only [fund, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_sq]
  convert (h.div_const 2).const_mul (-(2 * Real.pi)⁻¹) using 1 <;> try rfl
  · funext t
    rw [Real.log_sqrt (show 0 ≤ (t - x.re)^2 + x.im^2 by positivity)]
    rfl
  · norm_num
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

def K := H.indicator (poisson phi (fun _ => -1) 0)

lemma formula (x : ℂ) (hx : x ∈ H) :
    K x = x.re / (Real.pi * (x.re^2 + x.im^2)) := by
  change 0 < x.re at hx
  have h := (dFund x hx.ne').sub (dFund (mirror x) (neg_ne_zero.mpr hx.ne'))
  unfold K
  rw [indicator_of_mem (show x ∈ H from hx)]
  simp only [poisson, phi, smul_neg, zero_sub, neg_neg, Complex.real_smul, mul_one]
  refine (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 (by simp))).trans ?_
  simp only [mirror, neg_sq, div_eq_mul_inv, mul_inv_rev]
  ring

lemma scale (x : ℂ) : K ((2 : ℝ) • x) = (1/2 : ℝ) * K x := by
  have iffH : (2 : ℝ) • x ∈ H ↔ x ∈ H := by
    simp [H]
  by_cases hx : x ∈ H
  · rw [formula _ (iffH.mpr hx), formula _ hx]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [show (2 * x.re)^2 + (2 * x.im)^2 = 4 * (x.re^2 + x.im^2) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp only [K, indicator_of_notMem hx, indicator_of_notMem (mt iffH.mp hx), mul_zero]

lemma diverges : ¬ Integrable K := by
  intro hi
  have pos (x : ℂ) (hx : x ∈ H) : 0 < K x := by
    rw [formula x hx]
    change 0 < x.re at hx
    positivity
  have nn : 0 ≤ K := by
    intro x
    by_cases hx : x ∈ H
    · exact (pos x hx).le
    · simp [K, hx]
  have hp : 0 < ∫ x, K x := by
    apply (integral_pos_iff_support_of_nonneg nn hi).mpr
    exact lt_of_lt_of_le (op.measure_pos volume ⟨1, by simp [H]⟩)
      (measure_mono (fun x hx => (pos x hx).ne'))
  have he := Measure.integral_comp_smul volume K 2
  simp_rw [scale] at he
  rw [integral_const_mul, Complex.finrank_real_complex, smul_eq_mul] at he
  norm_num at he
  linarith

end HalfPlane153004

open HalfPlane153004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153004_c2.main) := by
  intro h
  exact diverges ((integrable_indicator_iff op.measurableSet).mpr
    (h ℂ (by simp) H (fun _ => -1) phi smooth corr 0 origin))
