import OMAReductions.R_oeis_a119748_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

open OMA.R_oeis_a119748_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a119748_R1_H1_R1.H3 := by
  intro m P inst hm
  have limit {i : ℕ} (hi : i ∈ range (Nat.sqrt (m-2))) : (i+1)^2 ≤ m-2 := by
    rw [sq]
    exact Nat.le_sqrt.mp (mem_range.mp hi)
  apply card_bij (fun i _ => m-(i+1)^2)
  · intro i hi
    obtain ⟨inr,p⟩ := mem_filter.mp hi
    have u := limit inr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,p,i+1,by omega,by omega⟩
  · intro i hi j hj eq
    have a := limit (mem_filter.mp hi).1
    have b := limit (mem_filter.mp hj).1
    have e : (i+1)^2=(j+1)^2 := by omega
    exact Nat.succ.inj (Nat.pow_left_injective two_ne_zero e)
  · intro v hv
    obtain ⟨l,p,b,hb,eq⟩ := mem_filter.mp hv
    have u := (mem_Icc.mp l).1
    have low : b ≤ Nat.sqrt (m-2) := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have e : m-(b-1+1)^2=v := by rw [Nat.sub_add_cancel hb]; omega
    exact ⟨b-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [e]; exact p⟩,e⟩
