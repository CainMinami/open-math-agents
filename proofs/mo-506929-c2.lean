import OMAStatements.S_mo_506929_c2
import Mathlib
-- ID: mo-506929-c2
-- UTC: 2027-01-01T13:38:50Z
-- SHA: 4085ad1696c52ce945b10c77846f5bb3c14c28ae
-- Model: GPT-6

open Finset OMA.S_mo_506929_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_506929_c2.main := by
  intro a ha hl _
  have hz : slots a 0 = 0 := by
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil a (show a ≠ [] by intro h; simp [h] at hl)
    have h := ha r hr
    unfold slots
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    exact ⟨r, hr, by cases r <;> simp_all⟩
  let N := a.sum
  let W (j : ℕ) := ∑ k ∈ range N, ((k+1).choose j : ℚ) / (k+2)
  have recW (j : ℕ) (hj : 0 < j) : W j + W (j+1) = ((N+1).choose (j+1) : ℚ) / (j+1) := by
    have hs (m : ℕ) : (∑ k ∈ range m, ((k+1).choose j : ℚ)) = ((m+1).choose (j+1) : ℚ) := by
      induction m with
      | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < j+1 by omega)]
      | succ m ih =>
        rw [sum_range_succ, ih, Nat.choose_succ_succ (m+1) j, Nat.cast_add, add_comm]
    unfold W
    rw [← sum_add_distrib, ← hs, sum_div]
    apply sum_congr rfl
    intro k _
    rw [← add_div, ← Nat.cast_add, ← Nat.choose_succ_succ' (k+1) j]
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (k+1) j)
    push_cast at h
    field_simp
    linarith
  have hw : ∀ (d j : ℕ) (hj : 0 < j) (hd : N < j+d), weight N j = W j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d hw =>
    intro j hj hd
    rw [weight]
    split
    · cases d with
      | zero => omega
      | succ d =>
        rw [hw d (by omega) (j+1) (by omega) (by omega)]
        exact sub_eq_of_eq_add (recW j hj).symm
    · symm
      apply sum_eq_zero
      intro k hk
      simp only [mem_range] at hk
      simp [Nat.choose_eq_zero_of_lt (show k+1 < j by omega)]
  unfold value
  calc
    _ = ∑ k ∈ range N, ∑ j ∈ range N, (-1 : ℚ)^j * slots a (j+1) *
        (((k+1).choose (j+1) : ℚ) / (k+2)) := by
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hk
      rw [orderedCount, sum_range_succ', hz, mul_zero, add_zero, mul_sum, sum_div]
      refine Eq.trans ?_ (sum_subset (range_mono (show k+1 ≤ N by omega)) ?_)
      · apply sum_congr rfl
        intro j _
        rw [pow_add, pow_succ, pow_succ]
        have h : ((-1 : ℚ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linear_combination (-1 : ℚ)^j * ((k+1).choose (j+1) : ℚ) * slots a (j+1) / (k+2) * h
      · intro j _ hj
        simp only [mem_range] at hj
        simp [Nat.choose_eq_zero_of_lt (show k+1 < j+1 by omega)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, hw N (j+1) (by omega) (by omega)]
