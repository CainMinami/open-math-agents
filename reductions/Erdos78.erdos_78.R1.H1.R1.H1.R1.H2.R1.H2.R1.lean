import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos78.erdos_78.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step Erdos78.erdos_78.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Finset ComplexityTheory Erdos78

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ 0 < C ∧ ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧
    ∀ᶠ j : ℕ in atTop, ∃ d : ℕ, 2 ^ d ≤ C * j ∧
      ∃ F : Finset (Finset (Fin (2 ^ j))),
        (∀ R ∈ F, 0 < R.card ∧ R.card < 2 ^ d) ∧
        let G := SimpleGraph.fromRel (fun u v : Fin (2 ^ j) => b (j, (u : ℕ), (v : ℕ)))
        ∀ S : Finset (Fin (2 ^ j)), G.IsNClique (2 ^ d) S ∨ Gᶜ.IsNClique (2 ^ d) S →
          ((F.filter (· ⊆ S)).card : ZMod 2) = 1

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ 0 < C ∧ ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧
    ∀ᶠ j : ℕ in atTop, ∃ d : ℕ, 2 ^ d ≤ C * j ∧
      ∃ F : Finset (Finset (Fin (2 ^ j))),
        (∀ R ∈ F, 0 < R.card ∧ R.card < 2 ^ d) ∧
        let G := SimpleGraph.fromRel (fun u v : Fin (2 ^ j) => b (j, (u : ℕ), (v : ℕ)))
        ∀ S : Finset (Fin (2 ^ j)), G.IsNClique (2 ^ d) S ∨ Gᶜ.IsNClique (2 ^ d) S →
          ((F.filter (· ⊆ S)).card : ZMod 2) = 1

theorem main : H1 → H2 →
    OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1_H2_R1
