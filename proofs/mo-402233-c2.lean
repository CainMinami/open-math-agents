import OMAStatements.S_mo_402233_c2

open OMA.S_mo_402233_c2 Filter
namespace FibEvaluation
noncomputable section

def a (t : ℝ) (k : ℕ) := t^k / ∏ j ∈ Finset.range k, F j

lemma step (t : ℝ) (k : ℕ) : a t (k+1) = a t k * (t / F k) := by
  simp only [a, pow_succ, Finset.prod_range_succ, div_mul_div_comm]

lemma conv (t : ℝ) : Summable (a t) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * |t|)
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (N+5)] with n hn
  have h : 2 * |t| < F n := hN.trans_le (by
    unfold F
    exact_mod_cast (show N ≤ Nat.fib (n+1) from
      le_trans (by omega : N ≤ n+1) (Nat.le_fib_self (by omega))))
  have hp : 0 < F n := lt_of_le_of_lt (by positivity) h
  rw [step, norm_mul, mul_comm, Real.norm_eq_abs (t / F n), abs_div, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (norm_nonneg _)

lemma binet (n d : ℕ) :
    F (2*n+d) = φ^(2*n) * φ^(d+1) / Real.sqrt 5 *
      (1 - ((-1 : ℝ)^(d+1) / φ^(2*(d+1))) * ((φ^4)⁻¹)^n) := by
  have hp : 0 < φ := Real.goldenRatio_pos
  have hc : Real.goldenConj = -1 / φ :=
    (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)
  unfold F
  rw [Real.coe_fib_eq, hc, add_assoc, pow_add Real.goldenRatio (2*n), pow_add (-1 / φ) (2*n), div_pow (-1 : ℝ) φ (2*n), div_pow (-1 : ℝ) φ (d+1),
    pow_mul (-1 : ℝ) 2 n, show (-1 : ℝ)^2 = 1 by norm_num, one_pow,
    inv_pow, ← pow_mul, show 4*n = 2*n*2 by ring, pow_mul φ (2*n),
    mul_comm 2 (d+1), pow_mul φ (d+1)]
  change (φ^(2*n)*φ^(d+1) - _) / _ = _
  field_simp


lemma ratio (t A B C D : ℝ) :
    t / (A / Real.sqrt 5 * C) * (t / (B / Real.sqrt 5 * D)) =
      (5*t^2 / (A*B)) / (C*D) := by
  rw [div_mul_div_comm, mul_mul_mul_comm (A / _) C, div_mul_div_comm,
    ← sq (Real.sqrt 5), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), ← div_div, div_div_eq_mul_div]
  ring

lemma even (t : ℝ) (n : ℕ) :
    a t (2*n) = term (-(φ^2)⁻¹) ((φ^4)⁻¹) (-(5*t^2/φ^3)) n := by
  induction n with
  | zero => simp [a, term]
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega, step, step, ih, mul_assoc,
      binet n 1, show F (2*n) = _ from binet n 0, ratio]
    unfold term
    rw [Finset.prod_range_succ]
    congr 1
    norm_num
    rw [show φ^(2*n)*φ * (φ^(2*n)*φ^2) = φ^3 * (φ^4)^n by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma odd (t : ℝ) (n : ℕ) :
    a t (2*n+1) = t * term (-(φ^6)⁻¹) ((φ^4)⁻¹) (-(5*t^2/φ^5)) n := by
  induction n with
  | zero => simp [a, term, F]
  | succ n ih =>
    rw [show 2*n.succ+1 = 2*n+1+1+1 by omega, step, step, ih,
      mul_assoc (t * term _ _ _ _), binet n 1,
      show F (2*n+1+1) = _ from binet n 2, ratio]
    unfold term
    rw [Finset.prod_range_succ, ← mul_assoc t]
    congr 1
    norm_num
    rw [show φ^(2*n)*φ^2 * (φ^(2*n)*φ^3) = φ^5 * (φ^4)^n by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma eval (t : ℝ) : HasSum (a t) (value t) := by
  have he : Summable (fun n => a t (2*n)) :=
    (conv t).comp_injective (i := fun n => 2*n) (by intro i j h; dsimp at h; omega)
  have ho : Summable (fun n => a t (2*n+1)) :=
    (conv t).comp_injective (i := fun n => 2*n+1) (by intro i j h; dsimp at h; omega)
  have h := HasSum.even_add_odd (f := a t) he.hasSum ho.hasSum
  simp only [even, odd, tsum_mul_left] at h
  exact h

end
end FibEvaluation

open FibEvaluation in
theorem OMA.solution : type_of% @OMA.S_mo_402233_c2.main := by
  intro x
  have hp : 0 < φ := Real.goldenRatio_pos
  simp only [Real.rpow_mul_natCast hp.le]
  let t := φ ^ x
  have ht : t ≠ 0 := (Real.rpow_pos_of_pos hp x).ne'
  refine ⟨FibEvaluation.eval t, ?_⟩
  have h : HasSum (fun n => a t (n+1)) (value t - 1) := by
    rw [hasSum_nat_add_iff]
    simpa [a, F] using FibEvaluation.eval t
  have heq : (fun n : ℕ => a t (n+1) / t) =
      (fun n : ℕ => t^n / ∏ j ∈ Finset.range n, F (j+1)) := by
    funext n
    unfold a
    rw [Finset.prod_range_succ', pow_succ, show F 0 = 1 by simp [F], mul_one,
      div_right_comm, mul_div_cancel_right₀ _ ht]
  have hd := h.div_const t
  rw [heq] at hd
  exact hd
