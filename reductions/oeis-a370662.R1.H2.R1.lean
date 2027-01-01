import OMAReductions.R_oeis_a370662_R1

/-!
Split tail 9 ≤ r at r = 309.
-/

namespace OMA.R_oeis_a370662_R1_H2_R1

open OMA.S_oeis_a370662

def H1 : Prop :=
  ∀ r : ℕ, 9 ≤ r → r ≤ 309 → Odd r → ∃ d ∈ Nat.digits 3 (2 ^ r - 1), 2 ≤ d

def H2 : Prop :=
  ∀ r : ℕ, 309 < r → Odd r → ∃ d ∈ Nat.digits 3 (2 ^ r - 1), 2 ≤ d

theorem main : H1 → H2 → OMA.R_oeis_a370662_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 309
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a370662_R1_H2_R1
