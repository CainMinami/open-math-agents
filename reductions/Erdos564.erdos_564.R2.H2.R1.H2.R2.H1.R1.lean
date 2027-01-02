import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1_H2_R2

-- Reduction Erdos564.erdos_564.R2.H2.R1.H2.R2.H1.R1 of step Erdos564.erdos_564.R2.H2.R1.H2.R2.H1
-- Credit: @adavidzh

open Filter
open OMA.R_Erdos564_erdos_564_R2_H2_R1

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2_H1_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (a : ℕ), a % 2 = 0 ∧ 0 < a ∧ ∀ᶠ t : ℕ in atTop,
    ∃ f : Finset (Fin (2 ^ (2 ^ t))) → Fin 3,
      ¬ ∃ S : Finset (Fin (2 ^ (2 ^ t))), S.card = a * t ∧
        ∃ i : Fin 3, ∀ e : Finset (Fin (2 ^ (2 ^ t))),
          e ⊆ S → e.card = 3 → f e = i

/-- Second half. -/
def H2 : Prop :=
  ∃ (a : ℕ), a % 2 ≠ 0 ∧ 0 < a ∧ ∀ᶠ t : ℕ in atTop,
    ∃ f : Finset (Fin (2 ^ (2 ^ t))) → Fin 3,
      ¬ ∃ S : Finset (Fin (2 ^ (2 ^ t))), S.card = a * t ∧
        ∃ i : Fin 3, ∀ e : Finset (Fin (2 ^ (2 ^ t))),
          e ⊆ S → e.card = 3 → f e = i

theorem main : H1 → H2 →
    OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨a, _hc, hrest⟩
  exact ⟨a, hrest⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2_H1_R1
