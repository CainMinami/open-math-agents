import OMAReductions.R_oeis_a337455_R1_H2_R1
import Mathlib

open OMA.S_oeis_a337455

private lemma inSeq_infinite : (Set.ofPred InSeq).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  refine ⟨(B + 1) + ArithmeticFunction.cardFactors (B + 1), ?_, by omega⟩
  exact ⟨B + 1, Nat.succ_pos B, rfl⟩

private lemma id_le_nth_inSeq (k : ℕ) : k ≤ Nat.nth InSeq k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : Nat.nth InSeq k < Nat.nth InSeq (k + 1) :=
      Nat.nth_strictMono inSeq_infinite (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a337455_R1_H2_R1.H1 := by
  classical
  rintro ⟨D, M, _, hdens⟩
  refine ⟨D, M + 1, ?_⟩
  intro n hn
  unfold a
  have hM : M ≤ Nat.nth InSeq (n - 1) :=
    le_trans (by omega : M ≤ n - 1) (id_le_nth_inSeq (n - 1))
  have hbound := hdens (Nat.nth InSeq (n - 1)) hM
  rw [Nat.count_nth_of_infinite inSeq_infinite (n - 1)] at hbound
  exact hbound.trans (Nat.mul_le_mul_left D (Nat.sub_le n 1))
