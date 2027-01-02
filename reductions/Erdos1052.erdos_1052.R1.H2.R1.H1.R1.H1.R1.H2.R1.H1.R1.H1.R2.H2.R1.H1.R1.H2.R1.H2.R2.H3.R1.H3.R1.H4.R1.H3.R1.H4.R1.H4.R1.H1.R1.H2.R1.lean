import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Cover one subtree of the exact window at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private No37Window367.Covers No37Window367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1187042099195805696,742275323606898157,[607, 487, 367, 127, 47, 43],607,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1433040955279147008,896355539050834183,[733, 487, 127, 47, 43, 19],733,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1101137736754003968,688469534086793513,[563, 487, 367, 127, 43, 19],563,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1468183649005338624,918366998399967901,[751, 487, 367, 127, 43, 19],751,4),
    (1335422361595281408,835212596414351633,[683, 487, 367, 127, 47, 43],683,6),
    (1487707367742111744,930595586927264411,[761, 487, 367, 47, 43, 19],761,5),
    (1780563148793708544,1114024414836712061,[911, 487, 367, 127, 47, 43],911,5),
    (2014847773634985984,1260767477164270181,[1031, 487, 367, 127, 47, 19],1031,5),
    (2249132398476263424,1407510539491828301,[1151, 487, 367, 127, 47, 43, 19],1151,6),
    (2670844723190562816,1671648051681432917,[1367, 487, 367, 127, 47, 43],1367,6),
    (1511135830226239488,945269893160020223,[773, 487, 367, 127, 47, 19],773,6)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 No37Window367.table boundary
  1952371873677312 1222858852729651 [487, 367, 127, 47, 43, 19] 487 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1187042099195805696,742275323606898157,[607, 487, 367, 127, 47, 43],607,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1433040955279147008,896355539050834183,[733, 487, 127, 47, 43, 19],733,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1101137736754003968,688469534086793513,[563, 487, 367, 127, 43, 19],563,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1468183649005338624,918366998399967901,[751, 487, 367, 127, 43, 19],751,4),
    (1335422361595281408,835212596414351633,[683, 487, 367, 127, 47, 43],683,6),
    (1487707367742111744,930595586927264411,[761, 487, 367, 47, 43, 19],761,5),
    (1780563148793708544,1114024414836712061,[911, 487, 367, 127, 47, 43],911,5),
    (2014847773634985984,1260767477164270181,[1031, 487, 367, 127, 47, 19],1031,5),
    (2249132398476263424,1407510539491828301,[1151, 487, 367, 127, 47, 43, 19],1151,6),
    (2670844723190562816,1671648051681432917,[1367, 487, 367, 127, 47, 43],1367,6),
    (1511135830226239488,945269893160020223,[773, 487, 367, 127, 47, 19],773,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1187042099195805696,742275323606898157,[607, 487, 367, 127, 47, 43],607,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1433040955279147008,896355539050834183,[733, 487, 127, 47, 43, 19],733,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1101137736754003968,688469534086793513,[563, 487, 367, 127, 43, 19],563,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1468183649005338624,918366998399967901,[751, 487, 367, 127, 43, 19],751,4),
    (1335422361595281408,835212596414351633,[683, 487, 367, 127, 47, 43],683,6),
    (1487707367742111744,930595586927264411,[761, 487, 367, 47, 43, 19],761,5),
    (1780563148793708544,1114024414836712061,[911, 487, 367, 127, 47, 43],911,5),
    (2014847773634985984,1260767477164270181,[1031, 487, 367, 127, 47, 19],1031,5),
    (2249132398476263424,1407510539491828301,[1151, 487, 367, 127, 47, 43, 19],1151,6),
    (2670844723190562816,1671648051681432917,[1367, 487, 367, 127, 47, 43],1367,6),
    (1511135830226239488,945269893160020223,[773, 487, 367, 127, 47, 19],773,6)]
  let frontier : List (Nat × Nat × List Nat × Nat × Nat) := (f1 ++ f2) ++ (f3 ++ f4)
  have covers : ∀ st ∈ frontier, No37Window367.Covers st := by
    intro s listed p prime high mod3 far T allowed balance seen
    simp only [frontier,List.mem_append] at listed
    rcases listed with (i1 | i2) | (i3 | i4)
    · exact g1 p prime high mod3 far T allowed balance s i1 seen
    · exact g2 p prime high mod3 far T allowed balance s i2 seen
    · exact g3 p prime high mod3 far T allowed balance s i3 seen
    · exact g4 p prime high mod3 far T allowed balance s i4 seen
  have boundaryCover : ∀ s ∈ boundary, No37Window367.Covers s := by
    intro s listed
    change s ∈ frontier at listed
    exact covers s listed
  have root : No37Window367.Covers (1952371873677312,1222858852729651,[487, 367, 127, 47, 43, 19],487,4) :=
    No37Window367.of_check (st := (1952371873677312,1222858852729651,[487, 367, 127, 47, 43, 19],487,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
