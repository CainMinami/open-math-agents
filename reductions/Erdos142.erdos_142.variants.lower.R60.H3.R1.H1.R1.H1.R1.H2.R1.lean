import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1_H1_R1_H2_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ C : ℕ, ∀ d t : ℕ, (d + C) ^ C ≤ t →
    r k (2 ^ t) * 2 ^ d ≤ 2 ^ t

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ C : ℕ, ∀ d t : ℕ, (d + C) ^ C ≤ t →
    r k (2 ^ t) * 2 ^ d ≤ 2 ^ t

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R1_H1_R1_H2_R1
