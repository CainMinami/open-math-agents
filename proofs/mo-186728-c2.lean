import OMAStatements.S_mo_186728_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-186728-c2.lean (declaration OMA.S_mo_186728_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof. n = 1, X = {0, 1, 2} with the uniform probability measure, M = ℝ³ with the sup norm,
-- f(x) = e_x - (1/3)(1, 1, 1), c = 1, t = 13/20. Every coordinate of f(x) - f(y) is 0 or ±1, so
-- the bounded-differences hypothesis holds with c = 1; the mean of f is 0 (the integral is moved
-- from Fin 1 → X to X by `measurePreserving_funUnique`); ‖f(x)‖ = 2/3 > t for every x, so the
-- event has probability 1, while 2 exp(-2 t²) < 1 since exp(2 t²) ≥ 1 + 2t² + 2t⁴ > 2.
-- (Idea of a sup-norm example with equidistant values far from their mean: review issue #382229,
-- which uses four points in ℝ⁴; this proof uses three.)

namespace W62mo186728

open MeasureTheory

/-- The three values: `g a = e_a - (1/3)(1,1,1)` in `ℝ³` with the sup norm. -/
noncomputable def g (a : Fin 3) : Fin 3 → ℝ := fun j => if j = a then 2 / 3 else -1 / 3

noncomputable def μ0 : Measure (Fin 3) := (3 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure μ0 := ⟨by
  simp [μ0, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem g_sub_le (a b : Fin 3) : ‖g a - g b‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  simp only [Pi.sub_apply, g, Real.norm_eq_abs]
  split_ifs <;> norm_num

theorem g_norm (a : Fin 3) : 2 / 3 ≤ ‖g a‖ := by
  have := norm_le_pi_norm (g a) a
  simpa [g] using this

theorem integral_g : ∫ a, g a ∂μ0 = 0 := by
  rw [integral_fintype Integrable.of_finite]
  funext j
  simp only [μ0, Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three, Pi.zero_apply,
    measureReal_def, Measure.smul_apply, Measure.count_singleton, smul_eq_mul]
  fin_cases j <;> simp [g] <;> norm_num

theorem rhs_lt_one : 2 * Real.exp (-2 * (13 / 20 : ℝ) ^ 2 / 1) < 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 2 * (13 / 20 : ℝ) ^ 2) (by positivity)
  have e : -2 * (13 / 20 : ℝ) ^ 2 / 1 = -(2 * (13 / 20) ^ 2) := by ring
  rw [e, Real.exp_neg]
  have hpos := Real.exp_pos (2 * (13 / 20 : ℝ) ^ 2)
  rw [← div_eq_mul_inv, div_lt_one hpos]
  nlinarith

end W62mo186728

open MeasureTheory W62mo186728 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728_c2.main) := by
  intro h
  let F : (Fin 1 → Fin 3) → (Fin 3 → ℝ) := fun z => g (MeasurableEquiv.funUnique (Fin 1) (Fin 3) z)
  have key := h 1 (Fin 3) (fun _ => μ0) (fun _ => inferInstance) (Fin 3 → ℝ)
    F (fun _ => 1) (StronglyMeasurable.of_discrete)
    (fun x i y => by
      have hi : i = default := Subsingleton.elim _ _
      subst hi
      simpa [F, MeasurableEquiv.funUnique] using g_sub_le _ y)
    (13 / 20) (by norm_num)
  have hint : ∫ z, F z ∂(Measure.pi fun _ : Fin 1 => μ0) = 0 :=
    ((measurePreserving_funUnique μ0 (Fin 1)).integral_comp' g).trans integral_g
  have hset : {x : Fin 1 → Fin 3 | (13 / 20 : ℝ) < ‖F x - ∫ z, F z ∂(Measure.pi fun _ : Fin 1 => μ0)‖}
      = Set.univ := by
    ext x
    rw [hint]
    have := g_norm (MeasurableEquiv.funUnique (Fin 1) (Fin 3) x)
    simp only [Set.mem_univ, iff_true]
    show (13 / 20 : ℝ) < ‖F x - 0‖
    rw [sub_zero]
    show (13 / 20 : ℝ) < ‖g (MeasurableEquiv.funUnique (Fin 1) (Fin 3) x)‖
    linarith
  rw [hset, measure_univ] at key
  have hs : (∑ i : Fin 1, ((fun _ => (1 : ℝ)) i) ^ 2) = 1 := by simp
  rw [hs] at key
  have := (ENNReal.ofReal_lt_one).2 rhs_lt_one
  exact absurd key (not_le.2 this)
