import OMAReductions.R_Erdos207_erdos_207_R1_H2_R1

/-!
Refine H2 at g = 604.
-/

namespace OMA.R_Erdos207_erdos_207_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ g : ℕ, 302 < g → g ≤ 604 → ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∀ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 → ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card

def H2 : Prop :=
  ∀ g : ℕ, 604 < g → ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∀ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 → ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card

theorem main : H1 → H2 → OMA.R_Erdos207_erdos_207_R1_H2_R1.H2 := by
  intro h1 h2 g hlo
  by_cases h : g ≤ 604
  · exact h1 g hlo h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_Erdos207_erdos_207_R1_H2_R1_H2_R1
