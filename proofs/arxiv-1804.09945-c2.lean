import OMAStatements.S_arxiv_1804_09945_c2
import Mathlib

namespace W01E

theorem cs (μ x y : ℝ) (hμ : 0 ≤ μ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    μ + x * y ≤ Real.sqrt (μ + x ^ 2) * Real.sqrt (μ + y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x - y), mul_nonneg hμ (sq_nonneg (x - y))]

theorem hconv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) (hμ : 0 ≤ μ)
    (ξ η : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.sqrt (μ + ‖a • ξ + b • η‖ ^ 2) ≤
      a * Real.sqrt (μ + ‖ξ‖ ^ 2) + b * Real.sqrt (μ + ‖η‖ ^ 2) := by
  set x := ‖ξ‖
  set y := ‖η‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have htri : ‖a • ξ + b • η‖ ≤ a * x + b * y := by
    calc ‖a • ξ + b • η‖ ≤ ‖a • ξ‖ + ‖b • η‖ := norm_add_le _ _
      _ = a * x + b * y := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hn0 : 0 ≤ ‖a • ξ + b • η‖ := norm_nonneg _
  set A := Real.sqrt (μ + x ^ 2)
  set B := Real.sqrt (μ + y ^ 2)
  have hA : A ^ 2 = μ + x ^ 2 := Real.sq_sqrt (by positivity)
  have hB : B ^ 2 = μ + y ^ 2 := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAB := cs μ x y hμ hx hy
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ‖a • ξ + b • η‖ ^ 2 ≤ (a * x + b * y) ^ 2 := pow_le_pow_left₀ hn0 htri 2
  have hab2 : μ = μ * (a + b) ^ 2 := by rw [hab]; ring
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have e : (a * A + b * B) ^ 2 = a ^ 2 * (μ + x ^ 2) + b ^ 2 * (μ + y ^ 2) + 2 * (a * b) * (A * B) := by
    rw [← hA, ← hB]; ring
  have e2 : μ + (a * x + b * y) ^ 2 = a ^ 2 * (μ + x ^ 2) + b ^ 2 * (μ + y ^ 2) + 2 * (a * b) * (μ + x * y) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hAB hab0
  linarith

end W01E

open OMA.S_arxiv_1804_09945_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945_c2.main := by
  intro n p μ hp hμ
  have hrep : ∀ ξ : EuclideanSpace ℝ (Fin n × Fin n),
      integrand p μ ξ = Real.sqrt (μ + ‖ξ‖ ^ 2) ^ p := by
    intro ξ
    unfold integrand
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  refine ⟨convex_univ, ?_⟩
  intro ξ _ η _ a b ha hb hab
  rw [hrep, hrep, hrep, smul_eq_mul, smul_eq_mul]
  have hc := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (Real.sqrt_nonneg (μ + ‖ξ‖ ^ 2)))
    (Set.mem_Ici.mpr (Real.sqrt_nonneg (μ + ‖η‖ ^ 2))) ha hb hab
  simp only [smul_eq_mul] at hc
  refine le_trans ?_ hc
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (W01E.hconv μ hμ ξ η a b ha hb hab) (by linarith)
