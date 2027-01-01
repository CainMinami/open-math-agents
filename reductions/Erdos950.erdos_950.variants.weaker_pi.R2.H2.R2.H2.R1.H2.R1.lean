import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1

/-!
Refine H2 at j = 604.
-/

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1_H2_R1

open Filter
open scoped Nat.Prime

def H1 : Prop :=
  ∀ j : ℕ, 302 < j → j ≤ 604 → ∀ᶠ x : ℕ in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

def H2 : Prop :=
  ∀ j : ℕ, 604 < j → ∀ᶠ x : ℕ in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 604
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2_H2_R1_H2_R1
