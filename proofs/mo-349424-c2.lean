import OMAStatements.S_mo_349424_c2

open MeasureTheory OMA.S_mo_349424_c2
open scoped BigOperators

namespace GallagherConverse

noncomputable def freq (i j : ℝ) := 2 * Real.pi * (i - j)

noncomputable section

def kernel (r w : ℝ) :=
  (∫ t in (0 : ℝ)..r, Real.cos (w*t)) ^ 2 +
  (∫ t in (0 : ℝ)..r, Real.sin (w*t)) ^ 2

def innerCos (r w u : ℝ) :=
  ∫ t in (0 : ℝ)..r, Real.cos (w*(t-u))

lemma inner_eq (r w u : ℝ) :
    innerCos r w u =
      (∫ t in (0 : ℝ)..r, Real.cos (w*t)) * Real.cos (w*u) +
      (∫ t in (0 : ℝ)..r, Real.sin (w*t)) * Real.sin (w*u) := by
  unfold innerCos
  simp only [mul_sub, Real.cos_sub]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const] <;>
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma inner_cont (r w : ℝ) : Continuous (innerCos r w) := by
  simp_rw [show innerCos r w = fun u => _ from funext (inner_eq r w)]
  fun_prop

lemma kernel_eq (r w : ℝ) :
    (∫ u in (0 : ℝ)..r, innerCos r w u) = kernel r w := by
  simp_rw [inner_eq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp only [kernel, sq]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma kernel_lower (δ i j : ℝ) (hd : 0 < δ)
    (h : |i-j| ≤ (2*δ)⁻¹) :
    (δ/6)^2 ≤ kernel (δ/3) (freq i j) := by
  have hc : (∫ _t in (0 : ℝ)..δ/3, (1/2 : ℝ)) ≤
      ∫ t in (0 : ℝ)..δ/3, Real.cos (freq i j*t) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    have ht0 := ht.1
    have hb : |freq i j*t| ≤ Real.pi / 3 := by
      rw [freq, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      calc
        _ ≤ 2*Real.pi*(2*δ)⁻¹*(δ/3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) ht.2 ht0 (by positivity)
        _ = _ := by field_simp
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (freq i j*t)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hc
  unfold kernel
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable {N : ℕ}

def energy (a : Fin N → ℝ) (t : ℝ) :=
  ‖∑ n : Fin N, (a n : ℂ) *
    Complex.exp (Complex.I * ↑(2 * Real.pi * (n.val : ℝ) * t))‖ ^ 2

lemma expand_energy (a : Fin N → ℝ) (t : ℝ) :
    energy a t = ∑ i, ∑ j, a i * a j * Real.cos (freq i.val j.val * t) := by
  unfold energy
  have exp_swap (x : ℝ) : Complex.exp (Complex.I * ↑x) = Complex.exp (↑x * Complex.I) := by rw [mul_comm]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, exp_swap,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [freq, mul_sub, sub_mul, Real.cos_sub]
  ring

lemma int_sum (r : ℝ) (f : Fin N → Fin N → ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) :
    (∫ t in (0 : ℝ)..r, ∑ i, ∑ j, f i j t) =
      ∑ i, ∑ j, ∫ t in (0 : ℝ)..r, f i j t := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_finsetSum fun j _ => (hf i j).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ fun j _ => hf i j).intervalIntegrable _ _


lemma arc_bound (a : Fin N → ℝ) (δ : ℝ) (hd : 0 < δ) :
    (∑ i, ∑ j, a i*a j*kernel (δ/3) (freq i.val j.val)) ≤
      δ/3 * arcMean N a δ := by
  let r := δ/3
  let F := fun i j u => a i*a j*innerCos r (freq i.val j.val) u
  have hF : ∀ i j, Continuous (F i j) :=
    fun i j => continuous_const.mul (inner_cont _ _)
  have he : ∀ u, (∑ i, ∑ j, F i j u) =
      ∫ t in (0 : ℝ)..r, energy a (t-u) := by
    intro u
    simp_rw [expand_energy]
    rw [int_sum r (fun i j t => a i*a j*Real.cos (freq i.val j.val*(t-u)))
      (by intros; fun_prop)]
    simp only [intervalIntegral.integral_const_mul, F, innerCos]
  have hb : (∫ u in (0 : ℝ)..r, ∑ i, ∑ j, F i j u) ≤
      ∫ _u in (0 : ℝ)..r, arcMean N a δ := by
    have hcont : Continuous (fun u => ∑ i, ∑ j, F i j u) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hF i j
    apply intervalIntegral.integral_mono_on (by unfold r; positivity)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const
    intro u hu
    rw [he, intervalIntegral.integral_comp_sub_right]
    change _ ≤ ∫ t in -δ..δ, energy a t
    have hec : Continuous (energy a) := by unfold energy; fun_prop
    have hu0 := hu.1
    have hur := hu.2
    unfold r at *
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) _ (hec.intervalIntegrable _ _)
    exact Filter.Eventually.of_forall fun t => sq_nonneg _
  rw [int_sum r F hF, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hb
  simp only [F, intervalIntegral.integral_const_mul, kernel_eq] at hb
  exact hb

def overlap (H i j : ℝ) := Set.Icc (max (i-H) (j-H)) (min i j)

lemma pair_eq (H i j x b c : ℝ) :
    (if x ≤ i ∧ i ≤ x+H then b else 0) *
    (if x ≤ j ∧ j ≤ x+H then c else 0) =
    (overlap H i j).indicator (fun _ => b*c) x := by
  classical
  rw [Set.indicator_apply]
  simp only [overlap, Set.mem_Icc, max_le_iff, le_min_iff, sub_le_iff_le_add]
  split_ifs <;> simp <;> grind

lemma short_eq (a : Fin N → ℝ) (δ : ℝ) :
    shortMean N a δ = δ^2 * ∑ i, ∑ j,
      volume.real (overlap (2*δ)⁻¹ i.val j.val) * (a i*a j) := by
  let F := fun (i j : Fin N) =>
    (overlap (2*δ)⁻¹ i.val j.val).indicator (fun _ => a i*a j)
  have hi : ∀ i j, Integrable (F i j) := by
    intro i j
    unfold F overlap
    exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  unfold shortMean
  simp only [mul_pow]
  rw [integral_const_mul]
  congr 1
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum, pair_eq]
  change (∫ x, ∑ i, ∑ j, F i j x) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [F, overlap, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]

lemma pair_bound (δ i j : ℝ) (hd : 0 < δ) :
    δ * (δ^2 * volume.real (overlap (2*δ)⁻¹ i j)) ≤
      18 * kernel (δ/3) (freq i j) := by
  unfold overlap
  rw [Real.volume_real_Icc]
  let H := (2*δ)⁻¹
  have hp : 0 < H := by unfold H; positivity
  have h₁ := min_le_left i j
  have h₂ := min_le_right i j
  have h₃ := le_max_left (i-H) (j-H)
  have h₄ := le_max_right (i-H) (j-H)
  by_cases h : |i-j| ≤ H
  · have hv : max (min i j - max (i-H) (j-H)) 0 ≤ H :=
      max_le (by linarith) hp.le
    calc
      _ ≤ δ * (δ^2 * H) := by gcongr
      _ = 18 * (δ/6)^2 := by unfold H; field_simp; ring
      _ ≤ _ := by gcongr; exact kernel_lower δ i j hd h
  · have hv : min i j - max (i-H) (j-H) ≤ 0 := by
      by_contra! hn
      exact h (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [max_eq_right hv, mul_zero, mul_zero]
    unfold kernel
    positivity

end
end GallagherConverse

open GallagherConverse

theorem OMA.solution : type_of% @OMA.S_mo_349424_c2.main := by
  refine ⟨6, by norm_num, ?_⟩
  intro N a ha δ hd
  apply le_of_mul_le_mul_left _ hd
  rw [short_eq]
  calc
    _ ≤ 18 * (∑ i, ∑ j, a i*a j*kernel (δ/3) (freq i.val j.val)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_right (pair_bound δ i.val j.val hd)
        (mul_nonneg (ha i) (ha j))
      linarith only [h]
    _ ≤ 18 * (δ/3 * arcMean N a δ) :=
      mul_le_mul_of_nonneg_left (arc_bound a δ hd) (by norm_num)
    _ = _ := by ring
