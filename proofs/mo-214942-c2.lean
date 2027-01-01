import OMAStatements.S_mo_214942_c2
import Mathlib

/-!
Proof: mass one from `integral_gaussian`; the derivatives by the chain and quotient rules; the
delta limit from Mathlib's peak-function theorem `tendsto_integral_comp_smul_smul_of_integrable'`
applied to `φ u = exp(-u²)/√π`, since `G t y = c φ (c y)` with `c = 1/(2√t) → ∞`.
-/

namespace W8MO214942

open Filter MeasureTheory OMA.S_mo_214942_c2
open scoped Topology

noncomputable def φ (u : ℝ) : ℝ := Real.exp (-u ^ 2) / √Real.pi

lemma G_eq (t y : ℝ) (ht : 0 < t) : G t y = (2 * √t)⁻¹ * φ ((2 * √t)⁻¹ * y) := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have e1 : √(4 * Real.pi * t) = 2 * √Real.pi * √t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : -((2 * √t)⁻¹ * y) ^ 2 = -y ^ 2 / (4 * t) := by
    rw [mul_pow, inv_pow, mul_pow, hsq]; field_simp; ring
  unfold G φ
  rw [e1, e2]
  field_simp

lemma mass (t : ℝ) (ht : 0 < t) : ∫ x, G t x = 1 := by
  unfold G
  rw [integral_div]
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / (4 * t))) = fun x => Real.exp (-(1 / (4 * t)) * x ^ 2) := by
    funext x; ring_nf
  rw [e, integral_gaussian]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, div_self]
  exact (Real.sqrt_pos.2 (by positivity)).ne'

lemma dx (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => G t y) (-(x / (2 * t)) * G t x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const (4 * t)).exp).div_const (√(4 * Real.pi * t))
  refine HasDerivAt.congr_deriv (f := fun y => G t y) h ?_
  unfold G
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

lemma dxx (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => -(y / (2 * t)) * G t y) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * G t x) x := by
  have h := (((hasDerivAt_id x).div_const (2 * t)).neg).mul (dx t ht x)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  field_simp
  ring

lemma dt (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => G s x) ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * G t x) t := by
  have hA : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / 4)
    have e : (fun s : ℝ => -x ^ 2 / (4 * s)) = fun s => -x ^ 2 / 4 * s⁻¹ := by
      funext s; ring
    rw [e]
    refine h.congr_deriv ?_
    field_simp
  have hB : HasDerivAt (fun s : ℝ => √(4 * Real.pi * s)) (4 * Real.pi / (2 * √(4 * Real.pi * t))) t := by
    have h := ((hasDerivAt_id t).const_mul (4 * Real.pi)).sqrt (by simp; positivity)
    refine h.congr_deriv ?_
    simp only [id, mul_one]
  have hr : 0 < √(4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
  have h := hA.exp.div hB hr.ne'
  refine HasDerivAt.congr_deriv (f := fun s => G s x) h ?_
  have hsq : √(4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
  unfold G
  generalize √(4 * Real.pi * t) = r at hsq hr ⊢
  field_simp
  linear_combination (4 * t) * hsq

lemma c_tendsto : Tendsto (fun t : ℝ => (2 * √t)⁻¹) (𝓝[>] 0) atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have : Tendsto (fun t : ℝ => 2 * √t) (𝓝 0) (𝓝 (2 * √0)) :=
      (Real.continuous_sqrt.tendsto 0).const_mul 2
    simp only [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < 2 * √t
    positivity

lemma delta (g : ℝ → ℝ) (hg : Integrable g) (x₀ : ℝ) (h'g : ContinuousAt g x₀) :
    Tendsto (fun t => ∫ x, G t (x₀ - x) * g x) (𝓝[>] 0) (𝓝 (g x₀)) := by
  have hφ : ∀ u, 0 ≤ φ u := fun u => by unfold φ; positivity
  have h'φ : ∫ u, φ u = 1 := by
    unfold φ
    rw [integral_div]
    have e : (fun u : ℝ => Real.exp (-u ^ 2)) = fun u => Real.exp (-1 * u ^ 2) := by
      funext u; ring_nf
    rw [e, integral_gaussian, div_one, div_self (Real.sqrt_pos.2 Real.pi_pos).ne']
  have hdec : Tendsto (fun u : ℝ => ‖u‖ ^ Module.finrank ℝ ℝ * φ u) (Bornology.cobounded ℝ) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact, Module.finrank_self]
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1) one_pos 1).div_const √Real.pi
    rw [zero_div] at h
    refine h.congr (fun u => ?_)
    unfold φ
    simp [Real.rpow_one, mul_div_assoc]
  have key := (tendsto_integral_comp_smul_smul_of_integrable' (μ := volume) hφ h'φ hdec hg h'g).comp
    c_tendsto
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, Module.finrank_self, pow_one, smul_eq_mul]
  congr 1
  funext x
  rw [G_eq t (x₀ - x) ht]

end W8MO214942

open W8MO214942 in
theorem OMA.solution : type_of% @OMA.S_mo_214942_c2.main :=
  ⟨mass, fun t ht x => ⟨dt t ht x, dx t ht x, dxx t ht x⟩, delta⟩
