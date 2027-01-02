import OMAReductions.R_oeis_a172287_R2_H4_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a172287_R2_H4_R1.H1 := by
  intro F B drop M
  let C := ∑ i ∈ range (B+1), |F i|
  have base (n : ℕ) : F n ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ B
      · exact (le_abs_self _).trans (single_le_sum (f:=fun i => |F i|)
          (fun i _ => abs_nonneg _) (mem_range.mpr (by omega : n < B+1)))
      · exact (drop n (by omega)).le.trans (ih (n/2) (by omega))
  have step (k : ℕ) : ∃ A : ℕ, ∀ n : ℕ, A ≤ n → F n ≤ C-k := by
    induction k with
    | zero => exact ⟨0,fun n _ => by simpa using base n⟩
    | succ k ih =>
      obtain ⟨A,hA⟩ := ih
      refine ⟨2*A+B+1, ?_⟩
      intro n hn
      have h1 := hA (n/2) (by omega)
      have h2 := drop n (by omega)
      omega
  obtain ⟨A,hA⟩ := step (C-M).toNat
  exact ⟨A,fun n hn => by have := hA n hn; omega⟩
