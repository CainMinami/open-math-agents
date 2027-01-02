import OMAReductions.R_oeis_a230360_R2_H1_R1
import Mathlib

/-! Factor the generating function for unrestricted binary digits by position. -/

open OMA.S_oeis_a230360 Finset

private lemma binary_add (b m a : ℕ) (hb : 2 ≤ b) (ha : a < b) :
    BinaryIn b (a + b*m) ↔ a ≤ 1 ∧ BinaryIn b m := by
  by_cases h : a + b*m = 0
  · have : a = 0 ∧ m = 0 := by
      simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h
      omega
    simp [BinaryIn,this.1,this.2]
  · have hp : 0 < a + b*m := Nat.pos_of_ne_zero h
    unfold BinaryIn
    rw [Nat.digits_def' hb hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    simp

private lemma block_sum (b r : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (r*b), f j) = ∑ m ∈ range r, ∑ a ∈ range b, f (a+b*m) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm b r]
    simp only [add_comm (r*b)]

theorem digit_prod (b n : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    (∑ m ∈ (range (b^n)).filter (BinaryIn b), z^m) =
      ∏ i ∈ range n, (1 + z^(b^i)) := by
  induction n generalizing z with
  | zero => simp [sum_filter, BinaryIn]
  | succ n ih =>
    rw [pow_succ, sum_filter, block_sum, prod_range_succ']
    have row (m : ℕ) :
        (∑ a ∈ range b, if BinaryIn b (a+b*m) then z^(a+b*m) else 0) =
          (if BinaryIn b m then (z^b)^m else 0) * (1+z) := by
      have eq : (∑ a ∈ range 2, if BinaryIn b (a+b*m) then z^(a+b*m) else 0) =
          ∑ a ∈ range b, if BinaryIn b (a+b*m) then z^(a+b*m) else 0 := by
        apply sum_subset (range_mono hb)
        intro a ha hna
        rw [if_neg]
        rw [binary_add b m a hb (mem_range.mp ha)]
        simp only [mem_range] at hna
        omega
      rw [← eq, sum_range_succ, sum_range_one]
      simp only [binary_add b m 0 hb (by omega), binary_add b m 1 hb (by omega)]
      by_cases h : BinaryIn b m
      · simp [h, pow_add, pow_mul]; ring
      · simp [h]
    simp_rw [row]
    rw [← sum_mul, ← sum_filter, ih, pow_zero, pow_one]
    simp only [pow_succ' b, pow_mul z]

theorem OMA.solution : OMA.R_oeis_a230360_R2_H1_R1.H1 := digit_prod
