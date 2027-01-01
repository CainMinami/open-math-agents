import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Cover one subtree of the exact window at internal height 88. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1

open Finset
open scoped BigOperators
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private No37Window367.Covers No37Window367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

private def boundary : List (Nat × Nat × List Nat × Nat × Nat) := Id.run do
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1785428075429756928,1117223433683483263,[733, 607, 127, 61, 47, 43],733,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1829212415154192384,1144658661250062661,[751, 607, 367, 127, 61, 43],751,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1853537048334434304,1159900454342606771,[761, 607, 367, 61, 47, 43],761,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (2510302144200966144,1571428867841297741,[1031, 607, 367, 127, 61, 47],1031,5),
    (2802197742363869184,1754330384951827061,[1151, 607, 367, 127, 61, 47, 43],1151,6),
    (2670844723190562816,1672024702252088867,[1097, 607, 367, 127, 47, 43],1097,6),
    (1882726608150724608,1178190606053659703,[773, 607, 367, 127, 61, 47],773,6)]
  return (f1 ++ f2) ++ (f3 ++ f4)

private def checked : Prop := FastSharp.runOf 12 8 88 No37Window367.table boundary
  2432463318024192 1524179309254411 [607, 367, 127, 61, 47, 43] 607 4 ≠ 0

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1785428075429756928,1117223433683483263,[733, 607, 127, 61, 47, 43],733,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1829212415154192384,1144658661250062661,[751, 607, 367, 127, 61, 43],751,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (1853537048334434304,1159900454342606771,[761, 607, 367, 61, 47, 43],761,5)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (2510302144200966144,1571428867841297741,[1031, 607, 367, 127, 61, 47],1031,5),
    (2802197742363869184,1754330384951827061,[1151, 607, 367, 127, 61, 47, 43],1151,6),
    (2670844723190562816,1672024702252088867,[1097, 607, 367, 127, 47, 43],1097,6),
    (1882726608150724608,1178190606053659703,[773, 607, 367, 127, 61, 47],773,6)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 →
      False

theorem combine (certificate : checked) : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro g1 g2 g3 g4 p prime high mod3 far T allowed balance st member inv
  let f1 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1785428075429756928,1117223433683483263,[733, 607, 127, 61, 47, 43],733,4)]
  let f2 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1829212415154192384,1144658661250062661,[751, 607, 367, 127, 61, 43],751,4)]
  let f3 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (1853537048334434304,1159900454342606771,[761, 607, 367, 61, 47, 43],761,5)]
  let f4 : List (Nat × Nat × List Nat × Nat × Nat) := [
    (2510302144200966144,1571428867841297741,[1031, 607, 367, 127, 61, 47],1031,5),
    (2802197742363869184,1754330384951827061,[1151, 607, 367, 127, 61, 47, 43],1151,6),
    (2670844723190562816,1672024702252088867,[1097, 607, 367, 127, 47, 43],1097,6),
    (1882726608150724608,1178190606053659703,[773, 607, 367, 127, 61, 47],773,6)]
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
  have root : No37Window367.Covers (2432463318024192,1524179309254411,[607, 367, 127, 61, 47, 43],607,4) :=
    No37Window367.of_check (st := (2432463318024192,1524179309254411,[607, 367, 127, 61, 47, 43],607,4)) (frontier := boundary) boundaryCover certificate
  obtain rfl := List.mem_singleton.mp member
  exact root p prime high mod3 far T allowed balance inv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := combine (by
  unfold checked boundary
  decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
