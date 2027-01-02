import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Use invertibility modulo three to recover a repeated digit tail. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro r c M b hb hr hc
  have hd (i j : ℕ) (he : c i = c j) : r i = r j ∧ c (i+1) = c (j+1) := by
    have hi := (hc i).2
    have hj := (hc j).2
    have hv : b*r i ≡ b*r j [MOD 3] := by unfold Nat.ModEq; omega
    have heq := (Nat.ModEq.cancel_left_of_coprime hb.symm hv).eq_of_lt_of_lt (hr i) (hr j)
    rw [heq] at hi
    exact ⟨heq,by omega⟩
  have hm : Set.MapsTo c (range (M+2) : Finset ℕ) (range (M+1) : Finset ℕ) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hc i).1)
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  have heq (t : ℕ) : c (i+t) = c (j+t) := by
    induction t with
    | zero => exact he
    | succ t ih => exact (hd _ _ ih).2
  exact ⟨i,j,hne,fun t => (hd _ _ (heq t)).1⟩
