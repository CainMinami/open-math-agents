import OMAStatements.S_mo_34896
import Mathlib

-- Sort the data. Equal total distance makes the residual orthogonal
-- to the centered arithmetic progression, so its variance is excess.
namespace OMA.P_mo_34896

open Finset

noncomputable def sg {n : ℕ} (i j : Fin n) : ℝ :=
  (if j < i then 1 else 0) - (if i < j then 1 else 0)

lemma sg_anti {n : ℕ} (i j : Fin n) : sg i j = - sg j i := by simp [sg]

lemma abs_eq_sg {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y) (i j : Fin n) :
    |y i - y j| = sg i j * (y i - y j) := by
  unfold sg
  rcases lt_trichotomy i j with h | rfl | h
  · have := hy h.le
    rw [abs_of_nonpos (by linarith)]
    simp [h, not_lt.2 h.le]
  · simp
  · have := hy h.le
    rw [abs_of_nonneg (by linarith)]
    simp [h, not_lt.2 h.le]

lemma sum_sg {n : ℕ} (i : Fin n) : ∑ j, sg i j = 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) := by
  simp only [sg, sum_sub_distrib, sum_boole]
  rw [filter_gt_eq_Iio, filter_lt_eq_Ioi, Fin.card_Iio, Fin.card_Ioi]
  have hi : (i : ℕ) < n := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma S1_mono {n : ℕ} (y : Fin n → ℝ) (hy : Monotone y) :
    ∑ i, ∑ j, |y i - y j| = 4 * ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
  simp only [abs_eq_sg y hy, mul_sub, sum_sub_distrib]
  have h1 : ∑ i, ∑ j, sg i j * y i = ∑ i : Fin n, 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sum_sg]
  have h2 : ∑ i, ∑ j, sg i j * y j = - ∑ i : Fin n, 2 * ((i : ℝ) - ((n : ℝ) - 1) / 2) * y i := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_sg j, ← neg_mul, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => sg_anti i j
  rw [h1, h2, sub_neg_eq_add, ← two_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma sum_u {n : ℕ} : ∑ i : Fin n, ((i : ℝ) - ((n : ℝ) - 1) / 2) = 0 := by
  have h : ∑ i : Fin n, ∑ j : Fin n, sg i j = 0 := by
    have e : ∑ i : Fin n, ∑ j : Fin n, sg i j = - ∑ i : Fin n, ∑ j : Fin n, sg i j := by
      conv_rhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [sg_anti i j, neg_neg]
    linarith
  simp only [sum_sg, ← mul_sum] at h
  linarith

lemma S2_eq {n : ℕ} (z : Fin n → ℝ) :
    ∑ i, ∑ j, (z i - z j) ^ 2 = 2 * n * ∑ i, z i ^ 2 - 2 * (∑ i, z i) ^ 2 := by
  have e : ∀ i j, (z i - z j) ^ 2 = z i ^ 2 + z j ^ 2 - 2 * z i * z j := fun i j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

end OMA.P_mo_34896

open OMA.P_mo_34896 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_34896.main := by
  intro n hn x t h
  let y := x ∘ Tuple.sort x
  let p (i : Fin n) := |t| * ((i : ℝ) - (n-1)/2)
  have hp : Monotone p := fun i j hij => by
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr hij) le_rfl) (abs_nonneg _)
  have e (g : ℝ → ℝ) : ∑ i, ∑ j, g (y i - y j) = ∑ i, ∑ j, g (x i - x j) :=
    Fintype.sum_equiv (Tuple.sort x) _ _ fun i =>
      Fintype.sum_equiv (Tuple.sort x) _ _ fun j => rfl
  have d (i j : Fin n) : p i - p j = |t| * ((i : ℝ) - j) := by unfold p; ring
  have he : ∑ i, ∑ j, |y i - y j| = ∑ i, ∑ j, |p i - p j| := by
    rw [e (fun r => |r|), h]
    simp only [d, ← mul_sub, abs_mul, abs_abs]
  rw [S1_mono y (Tuple.monotone_sort x), S1_mono p hp] at he
  have hh : ∑ i, p i * (y i - p i) = 0 := by
    have hs := sub_eq_zero.mpr (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) he)
    rw [← sum_sub_distrib] at hs
    simp_rw [← mul_sub] at hs
    rw [← mul_zero |t|, ← hs, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc]
  have hz : ∑ i, p i = 0 := by simp only [p, ← mul_sum, sum_u, mul_zero]
  have hr : 0 ≤ ∑ i, ∑ j, ((y i - p i) - (y j - p j))^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hw (i) : (y i - p i)^2 = y i ^ 2 - p i ^ 2 - 2 * (p i * (y i - p i)) := by ring
  rw [S2_eq (fun i => y i - p i)] at hr
  simp only [hw, sum_sub_distrib, ← mul_sum, hh, hz] at hr
  have r : (∑ i, ∑ j, (p i - p j)^2) ≤ ∑ i, ∑ j, (y i - y j)^2 := by
    rw [S2_eq, S2_eq, hz]
    linarith
  rw [e (fun a => a^2)] at r
  simpa only [d, ← mul_sub, mul_pow, sq_abs] using r
