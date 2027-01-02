import OMAStatements.S_arxiv_2306_12308_c2
import Mathlib

/-
Route: completing the square, `√(p_a p_b) = exp(-(a-b)²/8) p_{(a+b)/2}`, so the Hellinger affinity is
`exp(-(a-b)²/8)`; `log(p_a / p_b)(x) = (a - b) x + (b² - a²)/2` has mean `(a-b)²/2` under `N(a, 1)`.
For the comparison, `1 - e^{-u} ≥ u e^{-u} ≥ u e^{-M²/2}` for `0 ≤ u = (a-b)²/8 ≤ M²/2`.
-/

namespace K2_arxiv_2306_12308

open OMA.S_arxiv_2306_12308_c2 ProbabilityTheory MeasureTheory

lemma p_eq (θ x : ℝ) : p θ x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - θ) ^ 2 / 2) := by
  simp [p, gaussianPDFReal_def]

lemma p_nonneg (θ x : ℝ) : 0 ≤ p θ x := gaussianPDFReal_nonneg _ _ _

lemma sqrt_mul_p (a b x : ℝ) :
    Real.sqrt (p a x) * Real.sqrt (p b x) = Real.exp (-(a - b) ^ 2 / 8) * p ((a + b) / 2) x := by
  rw [← Real.sqrt_mul (p_nonneg a x)]
  have hsq : p a x * p b x = (Real.exp (-(a - b) ^ 2 / 8) * p ((a + b) / 2) x) ^ 2 := by
    rw [p_eq, p_eq, p_eq]
    set A := (Real.sqrt (2 * Real.pi))⁻¹
    calc A * Real.exp (-(x - a) ^ 2 / 2) * (A * Real.exp (-(x - b) ^ 2 / 2))
        = A ^ 2 * Real.exp (-(x - a) ^ 2 / 2 + -(x - b) ^ 2 / 2) := by rw [Real.exp_add]; ring
      _ = A ^ 2 * Real.exp ((-(a - b) ^ 2 / 8 + -(x - (a + b) / 2) ^ 2 / 2) +
            (-(a - b) ^ 2 / 8 + -(x - (a + b) / 2) ^ 2 / 2)) := by congr 2; ring
      _ = (Real.exp (-(a - b) ^ 2 / 8) * (A * Real.exp (-(x - (a + b) / 2) ^ 2 / 2))) ^ 2 := by
          rw [Real.exp_add, Real.exp_add]; ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (p_nonneg _ x))]

lemma integral_p (θ : ℝ) : ∫ x, p θ x = 1 := integral_gaussianPDFReal_eq_one θ one_ne_zero

lemma integrable_p (θ : ℝ) : Integrable (p θ) := integrable_gaussianPDFReal θ 1

lemma hell (a b : ℝ) : hellingerSq (p a) (p b) = 2 * (1 - Real.exp (-(a - b) ^ 2 / 8)) := by
  unfold hellingerSq
  have hpt : ∀ x, (Real.sqrt (p a x) - Real.sqrt (p b x)) ^ 2 =
      p a x + p b x - 2 * (Real.exp (-(a - b) ^ 2 / 8) * p ((a + b) / 2) x) := by
    intro x
    rw [← sqrt_mul_p, sub_sq, Real.sq_sqrt (p_nonneg a x), Real.sq_sqrt (p_nonneg b x)]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun x => p a x + p b x) := (integrable_p a).add (integrable_p b)
  have i2 : Integrable (fun x => 2 * (Real.exp (-(a - b) ^ 2 / 8) * p ((a + b) / 2) x)) :=
    ((integrable_p _).const_mul _).const_mul 2
  rw [integral_sub i1 i2,
    integral_add (integrable_p a) (integrable_p b), integral_const_mul, integral_const_mul,
    integral_p, integral_p, integral_p]
  ring

lemma log_ratio (a b x : ℝ) : Real.log (p a x / p b x) = (a - b) * x + (b ^ 2 - a ^ 2) / 2 := by
  rw [p_eq, p_eq]
  have hA : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hA, ← Real.exp_sub, Real.log_exp]
  ring

lemma kl_eq (a b : ℝ) : kl (p a) (p b) = (a - b) ^ 2 / 2 := by
  unfold kl
  simp_rw [log_ratio]
  have h1 : ∫ x, p a x * ((a - b) * x + (b ^ 2 - a ^ 2) / 2) =
      ∫ x, ((a - b) * x + (b ^ 2 - a ^ 2) / 2) ∂(gaussianReal a 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  have hint : Integrable (fun x : ℝ => x) (gaussianReal a 1) :=
    (memLp_id_gaussianReal (μ := a) (v := 1) 1).integrable le_rfl
  rw [h1, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp
  ring

lemma compare (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    (a - b) ^ 2 / 2 ≤ 2 * Real.exp (M ^ 2 / 2) * (2 * (1 - Real.exp (-(a - b) ^ 2 / 8))) := by
  set u := (a - b) ^ 2 / 8 with hu
  have hu0 : 0 ≤ u := by positivity
  have hab : |a - b| ≤ 2 * M := (abs_sub a b).trans (by linarith)
  have huM : u ≤ M ^ 2 / 2 := by
    have : (a - b) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [hu]; nlinarith
  have hneg : -(a - b) ^ 2 / 8 = -u := by rw [hu]; ring
  rw [hneg]
  have e1 : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
    have h := Real.add_one_le_exp u
    have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-u)]
  have e2 : Real.exp (-(M ^ 2 / 2)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hprod2 : Real.exp (M ^ 2 / 2) * Real.exp (-(M ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have e3 : u ≤ Real.exp (M ^ 2 / 2) * (1 - Real.exp (-u)) := by
    have hpos := Real.exp_pos (M ^ 2 / 2)
    calc u = Real.exp (M ^ 2 / 2) * (u * Real.exp (-(M ^ 2 / 2))) := by
          rw [mul_left_comm, hprod2, mul_one]
      _ ≤ Real.exp (M ^ 2 / 2) * (u * Real.exp (-u)) := by gcongr
      _ ≤ Real.exp (M ^ 2 / 2) * (1 - Real.exp (-u)) := by gcongr
  have : (a - b) ^ 2 / 2 = 4 * u := by rw [hu]; ring
  rw [this]
  nlinarith

end K2_arxiv_2306_12308

open OMA.S_arxiv_2306_12308_c2 K2_arxiv_2306_12308 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308_c2.main := by
  intro a b
  refine ⟨hell a b, kl_eq a b, fun M ha hb => ?_⟩
  rw [kl_eq, hell]
  exact compare a b M ha hb
