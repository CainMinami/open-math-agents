import OMAReductions.R_oeis_a172287_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a172287_R2_H1_R1.H1 := by
  intro d hd f hf periodic s
  let R := ∑ i ∈ range d, f i
  have whole (a : ℕ) : (∑ i ∈ range d, f (a+i)) = R := by
    induction a with
    | zero => simp [R]
    | succ a ih =>
      have h := sum_range_succ (fun i => f (a+i)) d
      rw [sum_range_succ', periodic a, ih, Nat.add_zero] at h
      have hh : (∑ i ∈ range d, f (a+(i+1))) = R := by omega
      simpa only [Nat.succ_eq_add_one, add_assoc, add_comm 1] using hh
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    dsimp only
    by_cases h : n < d
    · rw [Nat.div_eq_of_lt h]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine ⟨sum_nonneg (fun i _ => hf _), ?_⟩
      exact (sum_le_sum_of_subset_of_nonneg (range_mono h.le)
        (fun i _ _ => hf (s+i))).trans_eq (whole s)
    · have hd' : d ≤ n := by omega
      have q : n/d = (n-d)/d+1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hd', Nat.add_div_right _ hd]
      have hs : (∑ i ∈ range n, f (s+i)) =
          (∑ i ∈ range (n-d), f (s+i)) + R := by
        conv_lhs => rw [← Nat.sub_add_cancel hd', sum_range_add]
        simp only [← add_assoc, whole (s+(n-d))]
      have hh := ih (n-d) (by omega)
      dsimp only at hh
      rw [hs,q,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      unfold R
      constructor <;> omega
