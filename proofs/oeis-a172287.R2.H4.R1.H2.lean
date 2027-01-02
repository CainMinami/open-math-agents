import OMAReductions.R_oeis_a172287_R2_H4_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a172287_R2_H4_R1.H2 := by
  intro g M A h
  let W := fun n : ℕ => ∑ p ∈ range n, ((n:ℤ)-p)*g p
  have step (n : ℕ) : W (n+1) = W n + ∑ p ∈ range (n+1), g p := by
    unfold W
    rw [sum_range_succ, sum_range_succ g]
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul]
    have he : ∀ i : ℕ, ((n:ℤ)+1-i)*g i = ((n:ℤ)-i)*g i + g i := by
      intro i
      ring
    simp_rw [he]
    rw [sum_add_distrib,add_assoc]
  have bound (n : ℕ) (hn : A ≤ n) : W n ≤ W A + ((n:ℤ)-A)*M := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [step]
      have ht := h (n+1) (by omega)
      push_cast
      linarith only [ih,ht]
  refine ⟨A + (W A - (A:ℤ)*M).toNat + 1, ?_⟩
  intro n hn
  change W n < (M+1)*n
  have hu : W A - (A:ℤ)*M < n := by omega
  linarith only [bound n (by omega),hu]
