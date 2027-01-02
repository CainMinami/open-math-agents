import OMAReductions.R_oeis_a000009_R3_H4_R1

/-!
Refine H2 at n = 614.
-/

namespace OMA.R_oeis_a000009_R3_H4_R1_H2_R1

open OMA.S_oeis_a000009

def H1 : Prop :=
  ∀ n : ℕ, 307 < n → n ≤ 614 → ¬ strictPartitionCount n ∣ partitionCount n + 1

/-! ## `q(n)` as a subset count -/

def H2 : Prop :=
  ∀ n : ℕ, 614 < n → ¬ strictPartitionCount n ∣ partitionCount n + 1

/-! ## `q(n)` as a subset count -/

theorem main : H1 → H2 → OMA.R_oeis_a000009_R3_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 614
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000009_R3_H4_R1_H2_R1
