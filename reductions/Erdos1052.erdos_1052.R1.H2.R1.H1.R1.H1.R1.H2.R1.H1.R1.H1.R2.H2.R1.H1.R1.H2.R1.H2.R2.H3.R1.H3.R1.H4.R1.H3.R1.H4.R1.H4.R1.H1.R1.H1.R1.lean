import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Cover one subtree of the exact window at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private No37Window367.Covers No37Window367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1127638784481951744,704936697035871647,[733, 383, 127, 61, 47, 43, 19],733,5)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1155292051676332032,722247557263219109,[751, 383, 367, 127, 61, 43, 19],751,5)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (934065914121289728,583760675444439413,[607, 383, 367, 127, 61, 47, 43],607,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (749710799492087808,468354940595456333,[487, 383, 367, 127, 47, 43, 19],487,5),
    (1401098871181934592,876121870395196549,[911, 383, 367, 127, 61, 47, 43],911,6),
    (866469038757249024,541445239333145617,[563, 383, 367, 127, 61, 43, 19],563,6),
    (2353600296766144512,1472384833781609129,[1531, 367, 127, 61, 47, 43, 19],1531,5),
    (2341309955790864384,1464691118125010257,[1523, 383, 367, 61, 47, 43, 19],1523,6),
    (1170654977895432192,731864701833967699,[761, 383, 367, 61, 47, 43, 19],761,6),
    (1585453985811136512,991527605244179629,[1031, 383, 367, 127, 61, 47, 19],1031,6),
    (2998843197968351232,1876304905753049909,[1951, 383, 367, 127, 47, 43, 19],1951,5),
    (2802197742363869184,1753205455247467957,[1823, 383, 367, 127, 61, 47, 43],1823,6)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 No37Window367.table boundary
  1536292621910016 961714457074859 [383, 367, 127, 61, 47, 43, 19] 383 5 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1127638784481951744,704936697035871647,[733, 383, 127, 61, 47, 43, 19],733,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1155292051676332032,722247557263219109,[751, 383, 367, 127, 61, 43, 19],751,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (934065914121289728,583760675444439413,[607, 383, 367, 127, 61, 47, 43],607,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (749710799492087808,468354940595456333,[487, 383, 367, 127, 47, 43, 19],487,5),
    (1401098871181934592,876121870395196549,[911, 383, 367, 127, 61, 47, 43],911,6),
    (866469038757249024,541445239333145617,[563, 383, 367, 127, 61, 43, 19],563,6),
    (2353600296766144512,1472384833781609129,[1531, 367, 127, 61, 47, 43, 19],1531,5),
    (2341309955790864384,1464691118125010257,[1523, 383, 367, 61, 47, 43, 19],1523,6),
    (1170654977895432192,731864701833967699,[761, 383, 367, 61, 47, 43, 19],761,6),
    (1585453985811136512,991527605244179629,[1031, 383, 367, 127, 61, 47, 19],1031,6),
    (2998843197968351232,1876304905753049909,[1951, 383, 367, 127, 47, 43, 19],1951,5),
    (2802197742363869184,1753205455247467957,[1823, 383, 367, 127, 61, 47, 43],1823,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1127638784481951744,704936697035871647,[733, 383, 127, 61, 47, 43, 19],733,5)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1155292051676332032,722247557263219109,[751, 383, 367, 127, 61, 43, 19],751,5)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (934065914121289728,583760675444439413,[607, 383, 367, 127, 61, 47, 43],607,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (749710799492087808,468354940595456333,[487, 383, 367, 127, 47, 43, 19],487,5),
    (1401098871181934592,876121870395196549,[911, 383, 367, 127, 61, 47, 43],911,6),
    (866469038757249024,541445239333145617,[563, 383, 367, 127, 61, 43, 19],563,6),
    (2353600296766144512,1472384833781609129,[1531, 367, 127, 61, 47, 43, 19],1531,5),
    (2341309955790864384,1464691118125010257,[1523, 383, 367, 61, 47, 43, 19],1523,6),
    (1170654977895432192,731864701833967699,[761, 383, 367, 61, 47, 43, 19],761,6),
    (1585453985811136512,991527605244179629,[1031, 383, 367, 127, 61, 47, 19],1031,6),
    (2998843197968351232,1876304905753049909,[1951, 383, 367, 127, 47, 43, 19],1951,5),
    (2802197742363869184,1753205455247467957,[1823, 383, 367, 127, 61, 47, 43],1823,6)]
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
  have root : No37Window367.Covers (1536292621910016,961714457074859,[383, 367, 127, 61, 47, 43, 19],383,5) :=
    No37Window367.of_check (st := (1536292621910016,961714457074859,[383, 367, 127, 61, 47, 43, 19],383,5)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
