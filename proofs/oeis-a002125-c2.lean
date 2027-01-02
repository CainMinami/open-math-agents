import OMAStatements.S_oeis_a002125_c2

-- Problem: oeis-a002125-c2
-- Upstream: open-math-agents statements/oeis-a002125-c2.lean (declaration OMA.S_oeis_a002125_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Show `PowerSeries.mk f * (1 - oddPrimeSeries) = 1` coefficientwise from the recurrence of `f`,
and `PowerSeries.mk a = (PowerSeries.mk f)^2` by Cauchy convolution; invertibility of
`(1 - oddPrimeSeries)^2` (constant term `1`) yields the closed-form generating function.
-/

namespace OMA.P1

open OMA.S_oeis_a002125_c2

private lemma f_mul_one_sub :
    PowerSeries.mk (fun n => (f n : ℚ)) * (1 - oddPrimeSeries) = 1 := by
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one]
    simp [oddPrimeSeries, f]
  | succ m =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero m), PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk, oddPrimeSeries]
    have hf_succ : (f (m + 1) : ℚ) =
        ∑ p ∈ Finset.range (m + 2),
          (if p.Prime ∧ 3 ≤ p then (f (m + 1 - p) : ℚ) else 0) := by
      conv_lhs => rw [f]
      push_cast
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.Prime ∧ 3 ≤ p <;> simp [hp]
    have hconv : (∑ j ∈ Finset.range (m + 1 + 1),
        (f j : ℚ) * (if (m + 1 - j).Prime ∧ 3 ≤ m + 1 - j then 1 else 0)) =
        ∑ p ∈ Finset.range (m + 2),
          (if p.Prime ∧ 3 ≤ p then (f (m + 1 - p) : ℚ) else 0) := by
      rw [← Finset.sum_range_reflect (fun p => if p.Prime ∧ 3 ≤ p then (f (m + 1 - p) : ℚ) else 0) (m + 2)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : m + 2 - 1 - j = m + 1 - j := by omega
      have hsub2 : m + 1 - (m + 1 - j) = j := by omega
      rw [hsub, hsub2]
      by_cases hp : (m + 1 - j).Prime ∧ 3 ≤ m + 1 - j <;> simp [hp]
    rw [hf_succ, hconv, sub_self]

private lemma a_eq_f_sq :
    PowerSeries.mk (fun n => (a n : ℚ)) = (PowerSeries.mk (fun n => (f n : ℚ))) ^ 2 := by
  ext n
  rw [sq, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp [PowerSeries.coeff_mk]

theorem sol_aux :
    PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - oddPrimeSeries) ^ 2)⁻¹ := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => (f n : ℚ))
  let Q : PowerSeries ℚ := (1 - oddPrimeSeries) ^ 2
  have hFQ : F ^ 2 * Q = 1 := by
    dsimp only [Q]
    calc F ^ 2 * (1 - oddPrimeSeries) ^ 2
        = (F * (1 - oddPrimeSeries)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [f_mul_one_sub]
      _ = 1 := one_pow 2
  have hQ_const : PowerSeries.constantCoeff Q ≠ 0 := by
    dsimp only [Q]
    simp [oddPrimeSeries]
  have hQ_inv : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q hQ_const
  rw [a_eq_f_sq]
  change F ^ 2 = Q⁻¹
  calc F ^ 2 = F ^ 2 * (Q * Q⁻¹) := by rw [hQ_inv, mul_one]
    _ = (F ^ 2 * Q) * Q⁻¹ := by ring
    _ = Q⁻¹ := by rw [hFQ, one_mul]

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a002125_c2.main := OMA.P1.sol_aux
