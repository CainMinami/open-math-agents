import OMAStatements.S_oeis_a114646_c2

open OMA.S_oeis_a114646_c2
open scoped BigOperators

namespace OMA

private def delta (j : ℕ) (t : ℕ) (v : ℚ) : ℚ := if j = t then v else 0

private theorem sum_delta {n : ℕ} (t : ℕ) (f : ℕ → ℚ) :
    (∑ j : Fin n, delta j.val t (f j.val)) = if t < n then f t else 0 := by
  by_cases h : t < n
  · rw [if_pos h, Finset.sum_eq_single (⟨t, h⟩ : Fin n)]
    · simp [delta]
    · intro j _ hj
      exact if_neg (fun e => hj (Fin.ext e))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    simp [delta, show j.val ≠ t by omega]

private theorem sum_delta_const {n : ℕ} (t : ℕ) (v : ℚ) :
    (∑ j : Fin n, delta j.val t v) = if t < n then v else 0 :=
  sum_delta t (fun _ => v)

private def d (n i : ℕ) : ℚ := if i + 1 < n then 2 else 1

private def b (n i j : ℕ) : ℚ :=
    delta j i (d n i) - delta j (i + 1) 1 -
      (if i = 0 then 0 else delta j (i - 1) 1)

private def B (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => b n i j

private theorem b_symm (n i j : ℕ) : b n i j = b n j i := by
  unfold b delta
  split_ifs <;> first | (subst_vars; rfl) | (exfalso; omega) | ring

private theorem delta_mul (j t : ℕ) (c v : ℚ) :
    delta j t c * v = delta j t (c * v) := by
  simp only [delta, ite_mul, zero_mul]

private theorem bands {n : ℕ} (i : Fin n) (f : ℕ → ℚ) :
    (∑ k : Fin n, b n i.val k.val * f k.val) =
    d n i.val * f i.val - (if i.val + 1 < n then f (i.val + 1) else 0) -
      (if i.val = 0 then 0 else f (i.val - 1)) := by
  simp only [b, sub_mul, delta_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_delta i.val (fun k => d n i.val * f k),
    sum_delta (i.val + 1) f, sum_delta (i.val - 1) f]
  rw [if_pos i.isLt, if_pos (show i.val - 1 < n by have := i.isLt; omega)]

private theorem left_mul (n : ℕ) : B n * M n = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  let f (k : ℕ) : ℚ := (min (k + 1) (j.val + 1) : ℕ)
  change (∑ k : Fin n, b n i.val k.val * f k.val) = (1 : Matrix (Fin n) (Fin n) ℚ) i j
  rw [bands, Matrix.one_apply]
  have il := i.isLt
  have jl := j.isLt
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [if_neg (show i ≠ j from fun e => by have := congrArg Fin.val e; omega)]
    have hf : f i.val = (i.val : ℚ) + 1 := by
      simp only [f, min_eq_left (show i.val + 1 ≤ j.val + 1 by omega), Nat.cast_add, Nat.cast_one]
    have hs : f (i.val + 1) = (i.val : ℚ) + 2 := by
      simp only [f, min_eq_left (show i.val + 1 + 1 ≤ j.val + 1 by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [hf, hs, if_pos (show i.val + 1 < n by omega)]
    simp only [d, if_pos (show i.val + 1 < n by omega)]
    split_ifs with h0
    · simp [h0]
    · have he : i.val - 1 + 1 = i.val := by omega
      simp only [f, he, min_eq_left (show i.val ≤ j.val + 1 by omega)]
      ring
  · have e : i = j := Fin.ext h
    subst j
    simp only [if_pos rfl, f, min_self, min_eq_right (show i.val + 1 ≤ i.val + 1 + 1 by omega), d]
    by_cases h0 : i.val = 0
    · simp [h0]
      split_ifs <;> norm_num
    · have he : i.val - 1 + 1 = i.val := by omega
      simp only [if_neg h0, he, min_eq_left (show i.val ≤ i.val + 1 by omega), Nat.cast_add, Nat.cast_one]
      split_ifs <;> ring
  · rw [if_neg (show i ≠ j from fun e => by have := congrArg Fin.val e; omega)]
    have h0 : i.val ≠ 0 := by omega
    have he : i.val - 1 + 1 = i.val := by omega
    simp only [if_neg h0, f, he, min_eq_right (show j.val + 1 ≤ i.val by omega),
      min_eq_right (show j.val + 1 ≤ i.val + 1 by omega),
      min_eq_right (show j.val + 1 ≤ i.val + 1 + 1 by omega), d]
    split_ifs <;> ring

private theorem inverse (n : ℕ) : (M n)⁻¹ = B n := Matrix.inv_eq_left_inv (left_mul n)

private def near (n i j : ℕ) : ℚ :=
  delta j i ((d n i)^2 + (if i + 1 < n then 1 else 0) + (if i = 0 then 0 else 1)) -
  delta j (i + 1) (d n i + d n (i + 1)) -
  (if i = 0 then 0 else delta j (i - 1) (d n i + d n (i - 1))) +
  delta j (i + 2) 1 + (if i < 2 then 0 else delta j (i - 2) 1)

set_option maxHeartbeats 1000000 in
private theorem sq_entry (n : ℕ) (i j : Fin n) :
    (B n * B n) i j = near n i.val j.val := by
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, b n i.val k.val * b n k.val j.val) = _
  rw [bands i (fun k => b n k j.val)]
  have il := i.isLt
  have jl := j.isLt
  obtain h | h | h | h | h | h :
      j.val = i.val ∨ j.val = i.val + 1 ∨ j.val + 1 = i.val ∨
      j.val = i.val + 2 ∨ j.val + 2 = i.val ∨
      (j.val + 2 < i.val ∨ i.val + 2 < j.val) := by omega
  all_goals
    by_cases hi : i.val + 1 < n <;> by_cases h0 : i.val = 0 <;> by_cases h2 : i.val < 2
    all_goals first | (exfalso; omega) |
      (simp (disch := omega) only [near, b, delta, if_pos, if_neg]; ring)

private theorem sq_symm (n : ℕ) (i j : Fin n) :
    (B n * B n) i j = (B n * B n) j i := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change b n i.val k.val * b n k.val j.val = b n j.val k.val * b n k.val i.val
  rw [b_symm n i.val k.val, b_symm n k.val j.val, mul_comm]

private def row (n i : ℕ) : ℚ :=
  ((d n i)^2 + (if i + 1 < n then 1 else 0) + (if i = 0 then 0 else 1))^2 +
  (if i + 1 < n then (d n i + d n (i + 1))^2 else 0) +
  (if i = 0 then 0 else (d n i + d n (i - 1))^2) +
  (if i + 2 < n then 1 else 0) + (if i < 2 then 0 else 1)

private theorem near_sq (n i j : ℕ) :
    (near n i j)^2 =
    delta j i (((d n i)^2 + (if i + 1 < n then 1 else 0) + (if i = 0 then 0 else 1))^2) +
    delta j (i + 1) ((d n i + d n (i + 1))^2) +
    (if i = 0 then 0 else delta j (i - 1) ((d n i + d n (i - 1))^2)) +
    delta j (i + 2) 1 + (if i < 2 then 0 else delta j (i - 2) 1) := by
  unfold near delta
  split_ifs <;> first | (exfalso; omega) | ring

private theorem a_rows (n : ℕ) : a n = ∑ i : Fin n, row n i.val := by
  unfold a
  rw [inverse, show (4 : ℕ) = 2 + 2 by decide, pow_add, pow_two]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  simp only [← sq_symm n i, sq_entry, ← pow_two, near_sq, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, sum_delta_const]
  have il := i.isLt
  unfold row
  split_ifs <;> first | (exfalso; omega) | rfl

private theorem a_small : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 47 ∧ a 3 = 117 := by
  simp only [a_rows, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [row, d, Fin.val_succ]

private theorem a_large (k : ℕ) : a (k + 4) = 70 * (k : ℚ) + 187 := by
  rw [a_rows, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [Finset.sum_congr rfl (g := fun _ => (70 : ℚ))]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [row, d, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    push_cast
    ring
  · intro i _
    have hi := i.isLt
    simp only [row, d, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | (exfalso; omega) | norm_num

private theorem rec_a (n : ℕ) (hn : 4 ≤ n) : a n = 2 * a (n - 1) - a (n - 2) := by
  obtain h | h | h : n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
  · subst n
    norm_num [show a 4 = 187 by simpa using a_large 0, a_small.2.2.1, a_small.2.2.2]
  · subst n
    norm_num [show a 4 = 187 by simpa using a_large 0, show a 5 = 257 by convert a_large 1 using 1 <;> norm_num,
      a_small.2.2.2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 6 + k = (k + 2) + 4 by omega, show (k + 2) + 4 - 1 = (k + 1) + 4 by omega,
      show (k + 2) + 4 - 2 = k + 4 by omega, a_large, a_large, a_large]
    push_cast
    ring

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a114646_c2.main := by
  refine ⟨?_, a_small.2.1, a_small.2.2.1, a_small.2.2.2, rec_a⟩
  let X : PowerSeries ℚ := PowerSeries.X
  change PowerSeries.mk a * (1 - X)^2 = X * (1 + 45 * X + 24 * X^2)
  rw [show PowerSeries.mk a * (1 - X)^2 =
    PowerSeries.mk a - (X * PowerSeries.mk a + X * PowerSeries.mk a) +
      X * (X * PowerSeries.mk a) by ring]
  rw [show X * (1 + 45 * X + 24 * X^2) =
    X + 45 • (X * X) + 24 • (X * (X * X)) by simp only [nsmul_eq_mul]; ring]
  ext n
  rcases n with _ | _ | _ | _ | n
  all_goals
    simp only [X, map_add, map_sub, map_nsmul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X,
      a_small.1, a_small.2.1, a_small.2.2.1, a_small.2.2.2]
  all_goals try norm_num
  have h := rec_a (n + 4) (by omega)
  change a (n + 4) = 2 * a (n + 3) - a (n + 2) at h
  simp only [if_neg (show n + 3 ≠ 1 by omega), if_neg (show n + 2 ≠ 1 by omega)]
  linarith
