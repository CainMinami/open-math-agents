import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Cover one subtree of the exact window at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private No43Via4773367.Covers No43Via4773367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (89502985027742158878582767616,55882021967311864040760242903,[8191, 6091, 1531, 367, 73, 47, 31, 11],8191,6)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (7116383514906862804795392,4443332228954058510621221,[3967, 1531, 1523, 367, 73, 47, 11],3967,6),
    (14691888546904490951835648,9174523389806577580160933,[8191, 1531, 1523, 367, 73, 47, 31, 11],8191,6),
    (102089342297268399970883469312,63741390702062598673278348119,[9343, 6091, 1531, 367, 47, 31, 11],9343,6),
    (10452188287519454744543232,6526669245806730259992401,[5827, 1531, 1523, 367, 73, 11],5827,6),
    (5491523770827826085756928,3428545488487111948830743,[3061, 1523, 367, 73, 47, 31, 11],3061,6),
    (128310919942114735579843264512,80115075566126629157691067319,[11743, 6091, 1531, 73, 47, 31, 11],11743,6)]
  return f1 ++ f2

private def checked : Prop := FastSharp.runOf 12 8 88 No43Via4773367.table boundary
  1793443426135802118144 1120073664974554703963 [1531, 1523, 367, 73, 47, 31, 11] 1531 6 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (89502985027742158878582767616,55882021967311864040760242903,[8191, 6091, 1531, 367, 73, 47, 31, 11],8191,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (7116383514906862804795392,4443332228954058510621221,[3967, 1531, 1523, 367, 73, 47, 11],3967,6),
    (14691888546904490951835648,9174523389806577580160933,[8191, 1531, 1523, 367, 73, 47, 31, 11],8191,6),
    (102089342297268399970883469312,63741390702062598673278348119,[9343, 6091, 1531, 367, 47, 31, 11],9343,6),
    (10452188287519454744543232,6526669245806730259992401,[5827, 1531, 1523, 367, 73, 11],5827,6),
    (5491523770827826085756928,3428545488487111948830743,[3061, 1523, 367, 73, 47, 31, 11],3061,6),
    (128310919942114735579843264512,80115075566126629157691067319,[11743, 6091, 1531, 73, 47, 31, 11],11743,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro g1 g2 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (89502985027742158878582767616,55882021967311864040760242903,[8191, 6091, 1531, 367, 73, 47, 31, 11],8191,6)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (7116383514906862804795392,4443332228954058510621221,[3967, 1531, 1523, 367, 73, 47, 11],3967,6),
    (14691888546904490951835648,9174523389806577580160933,[8191, 1531, 1523, 367, 73, 47, 31, 11],8191,6),
    (102089342297268399970883469312,63741390702062598673278348119,[9343, 6091, 1531, 367, 47, 31, 11],9343,6),
    (10452188287519454744543232,6526669245806730259992401,[5827, 1531, 1523, 367, 73, 11],5827,6),
    (5491523770827826085756928,3428545488487111948830743,[3061, 1523, 367, 73, 47, 31, 11],3061,6),
    (128310919942114735579843264512,80115075566126629157691067319,[11743, 6091, 1531, 73, 47, 31, 11],11743,6)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := f1 ++ f2
  have covers : ∀ st ∈ frontier, No43Via4773367.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with i1 | i2
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
  have boundaryCover : ∀ s ∈ boundary, No43Via4773367.Covers s := by
    intro s listed
    change s ∈ frontier at listed
    exact covers s listed
  have root : No43Via4773367.Covers (1793443426135802118144,1120073664974554703963,[1531, 1523, 367, 73, 47, 31, 11],1531,6) :=
    No43Via4773367.of_check (st := (1793443426135802118144,1120073664974554703963,[1531, 1523, 367, 73, 47, 31, 11],1531,6)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
