import OMAReductions.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a249949

theorem OMA.solution : OMA.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro q k pos hit chain
  classical
  refine ⟨Nat.count IsSingle q + 1, by omega, ?_⟩
  have single : IsSingle q := chain 0 pos
  rw [a,Nat.add_sub_cancel,Nat.nth_count single,gens]
  let S : Set ℕ := {d | 1 ≤ d ∧ IsDouble (parent^[d] q)}
  have hk : k ∈ S := ⟨pos,hit⟩
  apply le_antisymm (Nat.sInf_le hk)
  by_contra! lt
  obtain ⟨_,_,l,r⟩ := chain (sInf S) lt
  have h : sInf S ∈ S := Nat.sInf_mem ⟨k,hk⟩
  have two := h.2.2
  omega

