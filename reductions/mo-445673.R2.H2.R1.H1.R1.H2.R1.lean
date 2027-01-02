import OMAReductions.R_mo_445673_R2_H2_R1_H1_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_mo_445673_R2_H2_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_mo_445673 (f U)

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → Even n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → Even n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

theorem main : H1 → H2 → OMA.R_mo_445673_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_445673_R2_H2_R1_H1_R1_H2_R1
