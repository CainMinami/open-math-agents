import OMAReductions.R_mo_369515_R1_H1_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_mo_369515_R1_H1_R1_H2_R1

open OMA.S_mo_369515
open Polynomial (X)

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → Even n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → Even n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

theorem main : H1 → H2 → OMA.R_mo_369515_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_369515_R1_H1_R1_H2_R1
