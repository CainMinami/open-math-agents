import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Cover one subtree of the exact window at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private No43Via4773367.Covers No43Via4773367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (794263285527478272,496217199937863283,[1033, 383, 367, 127, 73, 31],1033,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (571500855350525952,356911306441270493,[743, 383, 367, 127, 73, 47, 11],743,6),
    (543056077939202454613751651893248,339075470987840520205687908040361,[6203, 6121, 3967, 367, 127, 73],6203,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro g1 g2 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (794263285527478272,496217199937863283,[1033, 383, 367, 127, 73, 31],1033,5)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (571500855350525952,356911306441270493,[743, 383, 367, 127, 73, 47, 11],743,6),
    (543056077939202454613751651893248,339075470987840520205687908040361,[6203, 6121, 3967, 367, 127, 73],6203,6)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := f1 ++ f2
  have covers : ∀ st ∈ frontier, No43Via4773367.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with i1 | i2
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
  let prior : List (Nat × Nat × List Nat × Nat × Nat) := [
    (794263285527478272,496217199937863283,[1033, 383, 367, 127, 73, 31],1033,5),
    (571500855350525952,356911306441270493,[743, 383, 367, 127, 73, 47, 11],743,6),
    (543056077939202454613751651893248,339075470987840520205687908040361,[6203, 6121, 3967, 367, 127, 73],6203,6)]
  have complete : prior.toFinset = frontier.toFinset := by
    dsimp only [prior,frontier,f1,f2]
    decide +kernel
  change st ∈ prior at member
  have found := List.mem_toFinset.mpr member
  rw [complete] at found
  exact covers st (List.mem_toFinset.mp found) p prime high mod3 far T allowed balance inv

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
