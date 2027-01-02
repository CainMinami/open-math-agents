import OMAStatements.S_oeis_a080692
import Mathlib

namespace A080692

open Filter Finset

/-- second-difference basis -/
noncomputable def B (i c : ℕ) : ℝ :=
  (if c = 0 then (i : ℝ) else 0) - (if c = 1 then 1 else 0) + (if c = i + 1 then 2 else 0) -
    (if c = 2 * i + 2 then 1 else 0)

noncomputable def S (j c : ℕ) : ℝ := if j = 0 then 1 else ((c + 1 - j : ℕ) : ℝ)

lemma BS (n i c : ℕ) (hc : c < n) :
    ∑ j ∈ range n, B i j * S j c = ((min |(i : ℤ) - c| (i + 1) : ℤ) : ℝ) := by
  have key : ∀ (a : ℝ) j, (if j + 1 < n then a * S (j+1) c else 0) = a * (c - j : ℕ) := by
    intro a j
    split_ifs
    · simp [S]
    · simp [show c - j = 0 by omega]
  have h : min |(i : ℤ) - c| (i + 1) = i - c + 2 * (c - i : ℕ) - (c - (2 * i + 1) : ℕ) := by
    rw [abs_eq_max_neg]; omega
  simp only [h, B, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_range]
  rw [if_pos (by omega), key _ 0, key _ i, key _ (2 * i + 1)]
  simp [S]

/-- the first row of the reduced matrix -/
lemma row (K j : ℕ) (hK : 0 < K) (hj : j < 2 ^ K + 1) :
    ∑ k ∈ range (K+1), (1/2) ^ k * B (2 ^ k - 1) j + (1/2) ^ K * B (2 ^ K) j =
      if j = 0 then (K : ℝ) + (1/2) ^ K else 0 := by
  have e : ∀ k, (1/2 : ℝ) ^ k * 2 ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  have h : ∀ k, (1/2 : ℝ) ^ k * B (2 ^ k - 1) j =
      (if j = 0 then 1 - (1/2) ^ k else 0) - (if j = 1 then (1/2) ^ k else 0) +
      ((if j = 2 ^ k then 2 * (1/2) ^ k else 0) -
        (if j = 2 ^ (k+1) then 2 * (1/2) ^ (k+1) else 0)) := by
    intro k
    have := Nat.one_le_two_pow (n := k)
    rw [B, show 2 ^ k - 1 + 1 = 2 ^ k by omega, show 2 * (2 ^ k - 1) + 2 = 2 ^ (k+1) by
      rw [pow_succ]; omega, Nat.cast_sub this]
    push_cast
    simp only [mul_add, mul_sub, mul_ite, e, mul_one, mul_zero, pow_succ]
    ring_nf
  have g : ∀ n, ∑ k ∈ range n, (1/2 : ℝ) ^ k = 2 - 2 * (1/2) ^ n := fun n => by
    rw [geom_sum_eq (by norm_num)]; ring
  rw [sum_congr rfl fun k _ => h k, sum_add_distrib, sum_sub_distrib,
    sum_range_sub' (fun k => if j = 2 ^ k then 2 * (1/2 : ℝ) ^ k else 0), sum_ite_irrel,
    sum_ite_irrel, sum_sub_distrib, g]
  have : 2 ≤ 2 ^ K := Nat.le_self_pow hK.ne' 2
  simp only [B, sum_const, card_range, if_neg (show j ≠ 2 ^ K + 1 by omega),
    if_neg (show j ≠ 2 * 2 ^ K + 2 by omega), if_neg (show j ≠ 2 ^ (K+1) by rw [pow_succ]; omega)]
  rcases j with _|_|j <;> simp [pow_succ] <;> ring

lemma abs_a (K : ℕ) (hK : 0 < K) :
    |((OMA.S_oeis_a080692.a (2 ^ K + 1) : ℤ) : ℝ)| = 2 ^ (2 ^ K - 1) * (K + (1/2) ^ K) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ K = m + 1 := ⟨2 ^ K - 1, by
    have := Nat.one_le_two_pow (n := K); omega⟩
  let P : Matrix (Fin (m+2)) (Fin (m+2)) ℝ := .of fun i j => B i j
  let c : ℕ → ℝ := fun i =>
    (∑ k ∈ range (K+1), if i = 2 ^ k - 1 then (1/2) ^ k else 0) + if i = 2 ^ K then (1/2) ^ K else 0
  let R := P.updateRow 0 (∑ k : Fin (m+2), c k • P k)
  have hc : c 0 = 1 := by
    have : ∀ k, 0 ≠ 2 ^ (k+1) - 1 := fun k => by
      have := Nat.one_lt_two_pow (Nat.succ_ne_zero k); omega
    simp [c, sum_range_succ', this, (Nat.two_pow_pos K).ne]
  have hR : R.det = P.det := by
    rw [Matrix.det_updateRow_sum P 0 fun k => c k, Fin.val_zero, hc, one_smul]
  have hr : ∀ j : Fin (m+2), R 0 j = if j.1 = 0 then (K : ℝ) + (1/2) ^ K else 0 := fun j => by
    simp only [R, P, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => c i * B i j)]
    simp only [c, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_range]
    rw [if_pos (show 2 ^ K < m+2 by omega), sum_congr rfl fun k hk => if_pos (show 2 ^ k - 1 < m+2 by
      have := Nat.pow_le_pow_right two_pos (mem_range_succ_iff.1 hk); omega), row K j hK (by omega)]
  have h1 : (OMA.S_oeis_a080692.M (m+2)).map (fun x : ℤ => (x : ℝ)) = P * .of fun i j => S i j := by
    ext i j
    exact (BS _ i j j.2).symm.trans (Fin.sum_univ_eq_sum_range (fun k => B i k * S k j) _).symm
  have hS : (Matrix.of fun i j : Fin (m+2) => S i j).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact prod_eq_one fun i _ => by simp [S]
    · intro i j (h : j.1 < i.1)
      simp only [Matrix.of_apply, S, if_neg (show i.1 ≠ 0 by omega), show j.1 + 1 - i.1 = 0 by omega,
        Nat.cast_zero]
  have h4 : (Matrix.of fun i j : Fin m => B (i+1) (j+2)).det = 2 ^ m := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact (prod_eq_pow_card (b := 2) fun i _ => by
        simp [B, show i.1 ≠ 2 * (i.1+1) by omega]).trans (by simp)
    · intro i j (h : j.1 < i.1)
      simp [B, show j.1 ≠ i.1 by omega, show j.1 ≠ 2 * (i.1+1) by omega]
  have h5 : ∀ j : Fin (m+1), B (m+1) (j+1) = if j = 0 then -1 else 0 := fun j => by
    have := j.2
    simp [B, show j.1 ≠ m + 1 by omega, show j.1 ≠ 2 * (m+1) + 1 by omega]
    split_ifs <;> simp
  have h2 : R.submatrix Fin.succ Fin.succ = .of fun i j : Fin (m+1) => B (i+1) (j+1) := by
    ext i j; simp [R, P]
  have h6 : (Matrix.of fun i j : Fin (m+1) => B (i+1) (j+1)).det = (-1) ^ m * -1 * 2 ^ m := by
    rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.val_last, h5, if_true, Fin.succ_ne_zero, if_false, mul_zero,
      zero_mul, sum_const_zero, add_zero, Fin.succAbove_last, Fin.succAbove_zero]
    exact congrArg _ h4
  rw [hm, OMA.S_oeis_a080692.a, Int.cast_mul, Int.cast_det, h1, Matrix.det_mul, hS, mul_one, ← hR,
    Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hr, Fin.val_zero, Fin.val_succ, if_true, Nat.add_one_ne_zero, if_false, mul_zero,
    zero_mul, sum_const_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero, h2, h6]
  rw [abs_mul, abs_mul (_ + _), abs_of_nonneg (by positivity : (0:ℝ) ≤ K + (1/2) ^ K)]
  simp [mul_comm]

lemma core (u : ℕ → ℝ) (γ : ℝ)
    (hu : ∀ K : ℕ, 0 < K → |u (2 ^ K + 1)| = 2 ^ (2 ^ K - 1) * (K + (1/2) ^ K))
    (h : Tendsto (fun n : ℕ => u n / ((2 : ℝ) ^ (n - 1) *
      ((1 / Real.sqrt 2) * (Real.log (n : ℝ) + γ) - 1))) atTop (nhds 1)) : False := by
  have hK : Tendsto (fun K : ℕ => (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
    (by norm_num)).div_atTop hK).const_add 1
  have hD := ((((((((Real.tendsto_log_comp_add_sub_log 1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).add_const γ).const_mul
    (1 / Real.sqrt 2)).sub_const 1).div_atTop hK).const_add
    (1 / Real.sqrt 2 * Real.log 2)).const_mul 2).abs
  have h1 := (h.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).abs
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heq := tendsto_nhds_unique (hN.div hD (by positivity)) (h1.congr' ?_)
  · rw [abs_one, add_zero, add_zero, abs_of_pos (by positivity),
      div_eq_one_iff_eq (by positivity)] at heq
    field_simp at heq
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [heq] at this
    nlinarith [Real.log_two_lt_d9]
  · filter_upwards [eventually_gt_atTop 0] with K hK0
    have e : 1 / Real.sqrt 2 * Real.log 2 +
        (1 / Real.sqrt 2 * (Real.log (2 ^ K + 1) - Real.log (2 ^ K) + γ) - 1) / K =
        (1 / Real.sqrt 2 * (Real.log (2 ^ K + 1) + γ) - 1) / K := by
      rw [Real.log_pow]; field_simp; ring
    have e2 : 2 ^ K + 1 - 1 = 2 ^ K - 1 + 1 := by
      have := Nat.one_le_two_pow (n := K); omega
    simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    rw [abs_div, hu K hK0, e, e2, pow_succ]
    simp only [abs_div, abs_mul, abs_pow, Nat.abs_ofNat, Nat.abs_cast]
    field_simp

end A080692

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080692.main) := fun h =>
  A080692.core (fun n => ((OMA.S_oeis_a080692.a n : ℤ) : ℝ)) _ A080692.abs_a h
