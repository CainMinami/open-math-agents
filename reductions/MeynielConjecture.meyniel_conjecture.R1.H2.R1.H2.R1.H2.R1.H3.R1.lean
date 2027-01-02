import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Reduction MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step MeynielConjecture.meyniel_conjecture.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1_H3_R1

open MeynielConjecture
open OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (K : ℕ), K % 2 = 0 ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v : V, (G.neighborSet v).ncard ^ 2 < Fintype.card V) →
    (∀ u v : V, G.dist u v ^ 2 < Fintype.card V) →
    ∀ b : ℕ, (∀ d : ℕ, 1 ≤ d → 2*d ≤ b →
      (∃ R : (Fin d → V) → Set V,
          ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
          (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
        ∀ f : Fin d → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
            (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
            ∀ x, f i x = p (h x)) →
          ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧
            Fintype.card V < 4 * s.ncard ∧ (Fintype.card V - s.ncard)^2 < d^2 * Fintype.card V)) → b^2 ≤ K * Fintype.card V

/-- Second half. -/
def H2 : Prop :=
  ∃ (K : ℕ), K % 2 ≠ 0 ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v : V, (G.neighborSet v).ncard ^ 2 < Fintype.card V) →
    (∀ u v : V, G.dist u v ^ 2 < Fintype.card V) →
    ∀ b : ℕ, (∀ d : ℕ, 1 ≤ d → 2*d ≤ b →
      (∃ R : (Fin d → V) → Set V,
          ((∀ x r, r ∈ R x → ∀ i, ¬ Step G (x i) r) ∧
          (∀ x r, r ∈ R x → ∀ y, (∀ i, Step G (x i) (y i)) → ∃ z, Step G r z ∧ z ∈ R y)) ∧
        ∀ f : Fin d → V → V, (∀ i, ∃ (p : ℕ → V) (h : V → ℕ),
            (∀ j, Step G (p j) (p (j+1))) ∧ (∀ x y, Step G x y → h x ≤ h y + 1) ∧
            ∀ x, f i x = p (h x)) →
          ∃ s : Set V, s ⊆ {r | ∃ z, Step G z r ∧ r ∈ R (fun i => f i z)} ∧ (G.induce s).Connected ∧
            Fintype.card V < 4 * s.ncard ∧ (Fintype.card V - s.ncard)^2 < d^2 * Fintype.card V)) → b^2 ≤ K * Fintype.card V

theorem main : H1 → H2 →
    OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨K, _hc, hrest⟩
  exact ⟨K, hrest⟩

end OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1_H2_R1_H2_R1_H3_R1
