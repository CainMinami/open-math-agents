import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1_H2_R2
import Mathlib

/-! Missing-pair certificate for maximal cube subgraphs. -/

open SimpleGraph Finset Filter
open OMA.R_Erdos86_erdos_86_R3_H2_R1 (rows_total degree_dirs deletion)
open scoped Classical

open OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2.H2 := by
  unfold H2
  intro P d hd b start n hn G hG hf
  have lower (j : ℕ) (hj : d ≤ j) : ∀ J : SimpleGraph (Fin j → Bool),
      J ≤ hypercube j → ¬ cycleGraph 4 ⊑ J →
      b * j * (j - 1 : ℝ) * 2^j ≤ P j J := by
    induction j, hj using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      intro J hJ hF
      let B := b * j * (j - 1 : ℝ)
      have tot := sum_le_sum (s := univ) (fun i _ => deletion j B ih J hJ hF i)
      rw [sum_add_distrib, sum_const, ← mul_sum, rows_total J hJ, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at tot
      change (↑(j+1 : ℕ) * (B * 2^(j+1)) + 2 * P (j+1) J ≤
        ↑(j+1 : ℕ) * P (j+1) J) at tot
      have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hd.trans hj
      apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) - 1 by linarith)
      unfold B at tot
      push_cast at tot ⊢
      linarith only [tot]
  let R (i : Fin (n+1)) := ∑ v, if G.Adj v (Function.update v i (!v i))
    then (0 : ℝ) else (n : ℝ) - G.degree v
  have hsum : ∑ _ : Fin (n+1), 2 * b * n * 2^(n+1) ≤ ∑ i, 2 * R i := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have h := lower (n+1) (by omega) G hG hf
    rw [show ∑ i, R i = P (n+1) G from rows_total G hG]
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨i, hi⟩

