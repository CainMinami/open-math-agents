import OMAStatements.S_mo_506929_c2
open Finset OMA.S_mo_506929_c2

private def column (N j : ℕ) : ℚ :=
  ∑ k ∈ range N, ((k+1).choose (j+1) : ℚ) / (k+2)

private lemma hockey (N j : ℕ) :
    (∑ k ∈ range N, ((k+1).choose (j+1) : ℚ)) = (N+1).choose (j+2) := by
  induction N with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < j+2 by omega)]
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (N+1) (j+1), Nat.cast_add, add_comm]

private lemma stepCol (N j : ℕ) :
    column N j + column N (j+1) = ((N+1).choose (j+2) : ℚ) / (j+2) := by
  unfold column
  rw [← sum_add_distrib, ← hockey, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h : (((k+1).choose (j+1) : ℚ) + (k+1).choose (j+2)) * (j+2) =
      ((k+1).choose (j+1) : ℚ) * (k+2) := by
    have e := Nat.choose_succ_right_eq (k+2) (j+1)
    rw [← Nat.choose_mul_succ_eq (k+1) (j+1), Nat.choose_succ_succ (k+1) (j+1)] at e
    exact_mod_cast e
  rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
  exact h

private lemma weights (N j : ℕ) : weight N (j+1) = column N j := by
  rw [weight]
  split
  · rw [weights N (j+1), sub_eq_iff_eq_add]
    simpa only [Nat.cast_add, Nat.cast_one, show (2 : ℚ) = 1+1 by norm_num, add_assoc] using (stepCol N j).symm
  · symm
    apply sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (show k+1 < j+1 from by
      have := mem_range.mp hk
      omega)]
termination_by N-j

private lemma emptySlots (a : List ℕ) (ha : ∀ r ∈ a, 0 < r) (hl : 1 < a.length) :
    slots a 0 = 0 := by
  cases a with
  | nil => simp at hl
  | cons r t =>
    have h := ha r (by simp)
    cases r with
    | zero => omega
    | succ r =>
      have hz : Nat.multichoose 0 (r+1) = 0 := by rw [Nat.multichoose]
      simp [slots, hz]

theorem OMA.solution : type_of% @OMA.S_mo_506929_c2.main := by
  intro a ha hl hm
  unfold value
  simp_rw [weights, column, mul_sum]
  rw [sum_comm (s := range a.sum) (t := range a.sum) (f := fun j k =>
    (-1 : ℚ)^j * slots a (j+1) * (((k+1).choose (j+1) : ℚ) / (k+2)))]
  refine sum_congr rfl fun k hk => ?_
  unfold orderedCount
  rw [sum_range_succ', emptySlots a ha hl, mul_zero, add_zero, mul_sum, sum_div]
  have hle : k+1 ≤ a.sum := mem_range.mp hk
  rw [← sum_range_add_sum_Ico (fun j => (-1 : ℚ)^j * slots a (j+1) *
    (((k+1).choose (j+1) : ℚ) / (k+2))) hle]
  have hz : (∑ j ∈ Ico (k+1) a.sum, (-1 : ℚ)^j * slots a (j+1) *
      (((k+1).choose (j+1) : ℚ) / (k+2))) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := (mem_Ico.mp hj).1
    simp [Nat.choose_eq_zero_of_lt (show k+1 < j+1 by omega)]
  rw [hz, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have hs : (-1 : ℚ)^k * (-1 : ℚ)^(k+1+(j+1)) = (-1 : ℚ)^j := by
    rw [← pow_add, show k+(k+1+(j+1)) = 2*(k+1)+j by omega, pow_add, pow_mul]
    norm_num
  rw [← mul_assoc, ← mul_assoc, hs]
  ring
