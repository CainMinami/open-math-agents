import OMAStatements.S_oeis_a330700_c2

open OMA.S_oeis_a330700_c2 Finset

private def w (i : ℕ) : ℤ := ↑(i - 1)

private theorem factor (i j : ℕ) :
    M i j = ((i : ℤ) + 1) * ((j : ℤ) + 1) - w i * w j := by
  unfold M w
  split
  · rename_i h
    rcases h with h | h
    · simp [show i - 1 = 0 by omega]
    · simp [show j - 1 = 0 by omega]
  · rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
    ring

private theorem squares (j : ℕ) :
    6 * (∑ i ∈ range j, ((j : ℤ) - i)^2) = (j : ℤ) * (j+1) * (2*j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ', mul_add]
    push_cast
    simp only [show ∀ i : ℤ, (j : ℤ) + 1 - (i + 1) = j - i by intro i; ring]
    rw [ih]
    ring

private theorem columnSum (j : ℕ) :
    6 * (∑ i ∈ range (j+1), (M i i * M (j+1) (j+1) - M i (j+1) * M (j+1) i)) =
    -6 * (j : ℤ)^2 - 4 * (j * (j+1) * (2*j+1) : ℤ) := by
  rw [sum_range_succ']
  have h (i : ℕ) : M (i+1) (i+1) * M (j+1) (j+1) - M (i+1) (j+1) * M (j+1) (i+1) =
      -4 * ((j : ℤ) - i)^2 := by
    simp only [factor, w, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  simp only [h, ← mul_sum]
  rw [← squares j]
  simp only [factor, w, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.zero_sub, Nat.cast_zero]
  ring

private theorem total (m : ℕ) :
    6 * e2 (m+1) = -(((m : ℤ)-1) * m * (2*(m : ℤ)^2 + 4*m - 1)) := by
  induction m with
  | zero => simp [e2]
  | succ m ih =>
    unfold e2 at *
    rw [sum_range_succ, mul_add, ih, columnSum]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a330700_c2.main := by
  constructor
  · rintro (_ | m) hn
    · omega
    rw [Nat.add_sub_cancel, a]
    have ht := total m
    have hm : (1 : ℤ) ≤ m := by omega
    have hp : 0 ≤ ((m : ℤ)-1) * m * (2*(m : ℤ)^2 + 4*m - 1) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by nlinarith)
    rw [abs_of_nonpos (by omega : e2 (m+1) ≤ 0)]
    omega
  · intro n k hk
    unfold exteriorTrace
    apply sum_eq_zero
    intro s hs
    have hc := (mem_powersetCard.mp hs).2
    let A : Matrix (↥s) (Fin 2) ℤ := Matrix.of fun i t =>
      if t = 0 then (i.val : ℤ) + 1 else w i.val
    let B : Matrix (Fin 2) (↥s) ℤ := Matrix.of fun t i =>
      if t = 0 then (i.val : ℤ) + 1 else -w i.val
    have he : (Matrix.of fun i j : ↥s => M i.val j.val) = A * B := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, A, B, factor, sub_eq_add_neg]
    rw [he]
    by_contra h
    have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin, Fintype.card_coe, hc] at hr
    omega
