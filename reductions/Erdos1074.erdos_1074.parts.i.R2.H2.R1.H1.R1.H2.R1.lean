import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1

/-!
Refine H2 at t = 10.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1_H2_R1

open Finset Erdos1074
open scoped Classical

def H1 : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ 10 → ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    let N := 2 ^ a
    let L := ⌈Real.exp ((t : ℝ) + 1)⌉₊
    let W := fun m : ℕ =>
      ((Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)).card
    (∑ m ∈ range N, (W m : ℤ) * (W m - 1 : ℤ)) ≤ ((t : ℤ)+2)^2 * N

def H2 : Prop :=
  ∀ t : ℕ, 10 < t → ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    let N := 2 ^ a
    let L := ⌈Real.exp ((t : ℝ) + 1)⌉₊
    let W := fun m : ℕ =>
      ((Nat.factorial m + 1).primeFactors.filter (fun p => N < p ∧ p ≤ N ^ L)).card
    (∑ m ∈ range N, (W m : ℤ) * (W m - 1 : ℤ)) ≤ ((t : ℤ)+2)^2 * N

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 10
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R1_H1_R1_H2_R1
