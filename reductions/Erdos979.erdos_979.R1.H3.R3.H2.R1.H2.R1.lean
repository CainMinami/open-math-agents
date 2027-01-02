import OMAReductions.R_Erdos979_erdos_979_R1_H3_R3_H2_R1

-- Reduction Erdos979.erdos_979.R1.H3.R3.H2.R1.H2.R1 of step Erdos979.erdos_979.R1.H3.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 4 ≤ k → ∃ t : ℕ, t + 2 ≤ k ∧
    let R := fun (n p q : ℕ) => Nat.Prime p ∧ Nat.Prime q ∧
      ∃ P : Multiset ℕ, P.card = t ∧ (∀ a ∈ P, Nat.Prime a) ∧
        p^k + q^k + (P.map (· ^ k)).sum = n
    ∀ m : ℕ, ∃ (n : ℕ) (x y : Fin m → ℕ),
      (Matrix.of fun i j => if R n (x i) (y j) then (1 : ZMod 2) else 0).det ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 4 ≤ k → ∃ t : ℕ, t + 2 ≤ k ∧
    let R := fun (n p q : ℕ) => Nat.Prime p ∧ Nat.Prime q ∧
      ∃ P : Multiset ℕ, P.card = t ∧ (∀ a ∈ P, Nat.Prime a) ∧
        p^k + q^k + (P.map (· ^ k)).sum = n
    ∀ m : ℕ, ∃ (n : ℕ) (x y : Fin m → ℕ),
      (Matrix.of fun i j => if R n (x i) (y j) then (1 : ZMod 2) else 0).det ≠ 0

theorem main : H1 → H2 →
    OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos979_erdos_979_R1_H3_R3_H2_R1_H2_R1
