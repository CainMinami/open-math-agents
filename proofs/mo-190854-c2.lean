import OMAStatements.S_mo_190854_c2
import Mathlib

namespace X6_190854

open OMA.S_mo_190854_c2

theorem partQ (n : ℕ) (p v : E n) : ‖v‖ ^ 2 ≤ Q p v ∧ Q p v ≤ (1 + ‖p‖ ^ 4) * ‖v‖ ^ 2 ∧
    (inner ℝ p v = 0 → Q p v = ‖v‖ ^ 2) ∧ Q p p = (1 + ‖p‖ ^ 4) * ‖p‖ ^ 2 := by
  have cs : |inner ℝ p v| ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm p v
  have cs2 : (inner ℝ p v) ^ 2 ≤ (‖p‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) cs 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Q; nlinarith [sq_nonneg (inner ℝ p v), sq_nonneg ‖p‖]
  · unfold Q
    have : ‖p‖ ^ 2 * (inner ℝ p v) ^ 2 ≤ ‖p‖ ^ 2 * (‖p‖ * ‖v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left cs2 (sq_nonneg _)
    nlinarith
  · intro h; unfold Q; rw [h]; ring
  · unfold Q; rw [real_inner_self_eq_norm_sq]; ring

theorem dx (a y : ℝ) : (fun z => deriv (fun w => U a w y) z) =
    fun z => Real.sqrt a * (Real.exp (Real.sqrt a * z) * Real.cos y) := by
  funext z
  have h := (((hasDerivAt_id' z).const_mul (Real.sqrt a)).exp).mul_const (Real.cos y)
  simp only [U]
  rw [h.deriv]; simp; ring

theorem dy (a x : ℝ) : deriv (U a x) = fun y => -(Real.exp (Real.sqrt a * x) * Real.sin y) := by
  funext y
  have h := (Real.hasDerivAt_cos y).const_mul (Real.exp (Real.sqrt a * x))
  unfold U
  rw [h.deriv]; ring

end X6_190854

open X6_190854 OMA.S_mo_190854_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_190854_c2.main := by
  refine ⟨partQ, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, ?_, ?_⟩
    · intro x y hy
      unfold U
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> [skip; skip] <;> linarith [abs_lt.mp hy, Real.pi_gt_three]
    · intro x y
      unfold xx yy
      rw [dx, dy]
      have h1 := ((((hasDerivAt_id' x).const_mul (Real.sqrt a)).exp).mul_const (Real.cos y)).const_mul
        (Real.sqrt a)
      have h2 := (Real.hasDerivAt_sin y).const_mul (Real.exp (Real.sqrt a * x))
      have h3 : HasDerivAt (fun y => -(Real.exp (Real.sqrt a * x) * Real.sin y))
          (-(Real.exp (Real.sqrt a * x) * Real.cos y)) y := h2.neg
      rw [h1.deriv, h3.deriv]
      have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
      simp only [id, mul_one]
      linear_combination (Real.exp (Real.sqrt a * x) * Real.cos y) * hs
    · unfold U
      simp only [mul_zero, Real.exp_zero, one_mul, Real.cos_zero, mul_one]
      ring_nf
  · intro C
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * max C 1)
    set a : ℝ := (m : ℝ) ^ 2 + 1 with ha
    refine ⟨a, by nlinarith [sq_nonneg (m : ℝ)], ?_⟩
    unfold U
    simp only [mul_zero, Real.exp_zero, one_mul, Real.cos_zero, mul_one]
    have hsq : (m : ℝ) ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by rw [ha]; linarith)
    have e1 : Real.sqrt a / 4 + 1 ≤ Real.exp (Real.sqrt a / 4) := Real.add_one_le_exp _
    have : Real.exp (Real.sqrt a * (1 / 4)) = Real.exp (Real.sqrt a / 4) := by ring_nf
    rw [this]
    have hC : C ≤ max C 1 := le_max_left _ _
    linarith
