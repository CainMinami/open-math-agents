import OMAStatements.S_oeis_a185726_c2

open OMA.S_oeis_a185726_c2
open Finset
open scoped Polynomial PowerSeries

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem data_match : Matches table := by
  unfold Matches
  decide +kernel

private theorem weight_shape : TwoQuadratics weight := by
  constructor
  · refine ⟨0, 0, 1, 2, 0, 1, ?_⟩
    intro i j h
    simp [weight, h]
  · refine ⟨1, 0, 0, 0, 2, 2, ?_⟩
    intro i j h
    simp [weight, not_le.mpr h]

private theorem last_eq (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ k ≤ n, ∑ x ∈ range (k+1), f x = ∑ x ∈ range (k+1), g x) :
    f n = g n := by
  cases n with
  | zero => simpa using h 0 le_rfl
  | succ n =>
    have e := h (n+1) le_rfl
    rw [sum_range_succ f (n+1), sum_range_succ g (n+1), h n (by omega)] at e
    exact Nat.add_left_cancel e

/-- 两次相邻差分恢复已知矩形内的权重。 -/
private theorem small_weights (w : ℕ → ℕ → ℕ) (hm : Matches (accumulate w))
    (i j : ℕ) (h : i+j ≤ 5) : w i j = weight i j := by
  apply last_eq (fun a => w a j) (fun a => weight a j) i
  intro a ha
  apply last_eq (fun b => ∑ x ∈ range (a+1), w x b)
    (fun b => ∑ x ∈ range (a+1), weight x b) j
  intro b hb
  have hp : position a b < 96 := by
    unfold position
    have ht := Nat.mul_le_mul (show a+b ≤ 5 by omega) (show a+b+1 ≤ 6 by omega)
    omega
  let u : Fin 14 := ⟨a, by omega⟩
  let v : Fin 14 := ⟨b, by omega⟩
  exact Option.some.inj ((hm u v hp).symm.trans (data_match u v hp))

/- 每一侧选取六个格点，确定总次数至多为二的六个系数。 -/
set_option maxHeartbeats 1200000 in
private theorem reconstruction (w : ℕ → ℕ → ℕ) (hw : TwoQuadratics w)
    (hm : Matches (accumulate w)) : w = weight := by
  have cell (x y : ℕ) (h : x+y ≤ 5) : (weight x y : ℚ) = (w x y : ℚ) := by
    rw [small_weights w hm x y h]
  funext i j
  apply Nat.cast_injective (R := ℚ)
  rcases le_or_gt i j with hij | hij
  · obtain ⟨a, b, c, d, e, f, q⟩ := hw.1
    have h00 := (cell 0 0 (by decide)).trans (q 0 0 (by decide))
    have h01 := (cell 0 1 (by decide)).trans (q 0 1 (by decide))
    have h02 := (cell 0 2 (by decide)).trans (q 0 2 (by decide))
    have h11 := (cell 1 1 (by decide)).trans (q 1 1 (by decide))
    have h12 := (cell 1 2 (by decide)).trans (q 1 2 (by decide))
    have h22 := (cell 2 2 (by decide)).trans (q 2 2 (by decide))
    norm_num [weight] at h00 h01 h02 h11 h12 h22
    have hc : a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 2 ∧ e = 0 ∧ f = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h00,h01,h02,h11,h12,h22]
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [q i j hij]
    simp [weight, hij]
  · obtain ⟨a, b, c, d, e, f, q⟩ := hw.2
    have h10 := (cell 1 0 (by decide)).trans (q 1 0 (by decide))
    have h20 := (cell 2 0 (by decide)).trans (q 2 0 (by decide))
    have h30 := (cell 3 0 (by decide)).trans (q 3 0 (by decide))
    have h21 := (cell 2 1 (by decide)).trans (q 2 1 (by decide))
    have h31 := (cell 3 1 (by decide)).trans (q 3 1 (by decide))
    have h32 := (cell 3 2 (by decide)).trans (q 3 2 (by decide))
    norm_num [weight] at h10 h20 h30 h21 h31 h32
    have hc : a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 2 ∧ f = 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h10,h20,h30,h21,h31,h32]
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [q i j hij]
    simp [weight, not_le.mpr hij]

private theorem first_column (i : ℕ) : entry i 0 = a049480 (i+1) := by
  induction i with
  | zero => norm_num [entry, table, accumulate, weight, a049480]
  | succ i ih =>
    have step : entry (i+1) 0 = entry i 0 + (((i : ℚ)+1)^2+2) := by
      simp only [entry, table, accumulate, Nat.zero_add, sum_range_one]
      rw [sum_range_succ]
      simp [weight]
    rw [step, ih]
    unfold a049480
    push_cast
    ring

/-- 新增一列时，若整列在对角线上方或对角线上，则可直接求和。 -/
private theorem column_sum (k n : ℕ) (h : n ≤ k+1) :
    (↑(∑ a ∈ range n, weight a k) : ℚ) = (n : ℚ) * ((k : ℚ)^2 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_add, ih (by omega)]
    rw [weight, if_pos (show n ≤ k by omega)]
    push_cast
    ring

private theorem next_entry (i j : ℕ) (h : i ≤ j+1) :
    entry i (j+1) = entry i j + ((i : ℚ)+1)*(((j : ℚ)+1)^2 + ((i : ℚ)+1)) := by
  unfold entry table accumulate
  rw [sum_range_succ, Nat.cast_add, column_sum (j+1) (i+1) (by omega)]
  push_cast
  rfl

private theorem first_row (j : ℕ) : entry 0 j = a081489 (j+1) := by
  induction j with
  | zero => norm_num [entry, table, accumulate, weight, a081489]
  | succ j ih =>
    rw [next_entry 0 j (by omega), ih]
    unfold a081489
    push_cast
    ring

private theorem third_diff (i j : ℕ) (h : i ≤ j+1) :
    entry i (j+3) - 3*entry i (j+2) + 3*entry i (j+1) - entry i j = 2*((i : ℚ)+1) := by
  rw [next_entry i (j+2) (by omega), next_entry i (j+1) (by omega), next_entry i j h]
  push_cast
  ring

private theorem recurrence (i j : ℕ) (h : i ≤ j+1) :
    entry i (j+4) = 4*entry i (j+3) - 6*entry i (j+2) + 4*entry i (j+1) - entry i j := by
  linear_combination third_diff i (j+1) (by omega) - third_diff i j h

open PowerSeries

private theorem coeff_difference (F : ℚ⟦X⟧) (n : ℕ) :
    coeff (n+1) (F * (1-X)) = coeff (n+1) F - coeff n F := by
  rw [mul_sub, mul_one, map_sub]
  have h := coeff_mul_X_pow F 1 n
  rw [pow_one] at h
  rw [h]

private theorem third_coeff (i k : ℕ) (h : i+3 ≤ k) :
    coeff k (rowSeries i * (1-X)^3) = 2*((i : ℚ)+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  rw [Nat.add_comm 3 j, pow_succ, ← mul_assoc, pow_succ, ← mul_assoc, pow_one]
  simp only [coeff_difference, rowSeries, coeff_mk]
  linear_combination third_diff i j (by omega)

/-- 一次差分的前 n+1 项相加，只剩下原级数的第 n 个系数。 -/
private theorem sum_differences (F : ℚ⟦X⟧) (n : ℕ) :
    ∑ k ∈ range (n+1), coeff k (F * (1-X)) = coeff n F := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n ih =>
    rw [sum_range_succ, ih, coeff_difference]
    ring

private theorem trunc_value (F : ℚ⟦X⟧) (n : ℕ) :
    (trunc (n+1) (F * (1-X))).eval 1 = coeff n F := by
  have hd : (trunc (n+1) (F * (1-X))).natDegree < n+1 := by
    by_cases hp : trunc (n+1) (F * (1-X)) = 0
    · simp [hp]
    have h := degree_trunc_lt (F * (1-X)) (n+1)
    rw [Polynomial.degree_eq_natDegree hp] at h
    exact_mod_cast h
  rw [Polynomial.eval_eq_sum_range' hd, ← sum_differences F n]
  refine sum_congr rfl ?_
  intro k hk
  rw [coeff_trunc, if_pos (mem_range.mp hk), one_pow, mul_one]

/-- 三阶差分最终恒定，再取一次差分就得到有限支撑的分子。 -/
private theorem row_rational (i : ℕ) :
    ∃ P : ℚ[X], rowSeries i * (1-X)^4 = (P : ℚ⟦X⟧) ∧
      P.eval 1 = 2*((i : ℚ)+1) := by
  let F := rowSeries i * (1-X)^3
  refine ⟨trunc (i+3+1) (F * (1-X)), ?_, ?_⟩
  · rw [pow_succ, ← mul_assoc]
    change F * (1-X) = _
    apply PowerSeries.ext
    intro k
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hk
    · rfl
    · cases k with
      | zero => omega
      | succ k =>
        rw [coeff_difference]
        exact sub_eq_zero.mpr ((third_coeff i (k+1) (by omega)).trans
          (third_coeff i k (by omega)).symm)
  · rw [trunc_value]
    exact third_coeff i (i+3) le_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a185726_c2.main :=
  ⟨data_match, weight_shape, reconstruction, first_column, first_row, recurrence, row_rational⟩
