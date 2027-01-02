import OMAReductions.R_Green74_green_74_variants_large_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 4760.
-/

namespace OMA.R_Green74_green_74_variants_large_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter Green74

def H1 : Prop :=
  ∀ d : ℕ, 2380 < d → d ≤ 4760 → (∀ᶠ N : ℕ in atTop, N ^ (d - 100) ≤ maxNoFiveCoplanar d N) →
    ∃ m > d, ∀ᶠ N : ℕ in atTop, N ^ (m - 100) ≤ maxNoFiveCoplanar m N

def H2 : Prop :=
  ∀ d : ℕ, 4760 < d → (∀ᶠ N : ℕ in atTop, N ^ (d - 100) ≤ maxNoFiveCoplanar d N) →
    ∃ m > d, ∀ᶠ N : ℕ in atTop, N ^ (m - 100) ≤ maxNoFiveCoplanar m N

theorem main : H1 → H2 → OMA.R_Green74_green_74_variants_large_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 4760
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Green74_green_74_variants_large_R1_H2_R1_H2_R1_H2_R1_H2_R1
