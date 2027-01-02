import OMAStatements.S_arxiv_1904_00702_c2

-- Reduction arxiv-1904.00702-c2.R1 of Intersection multiplicity of a sparse curve and a low-degree curve
-- Credit: @adavidzh

namespace OMA.R_arxiv_1904_00702_c2_R1
open OMA.S_arxiv_1904_00702_c2
open MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℕ), c % 2 = 0 ∧ ∀ (t : ℕ) (F G : MvPolynomial (Fin 2) ℂ),
      F.support.card ≤ t → G.support.card ≤ t →
      ∀ p : Fin 2 → ℂ, (∀ i, p i ≠ 0) → eval p F = 0 → eval p G = 0 →
        Module.Finite ℂ (LocalRing F G p) →
        Module.finrank ℂ (LocalRing F G p) ≤ t ^ c

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℕ), c % 2 ≠ 0 ∧ ∀ (t : ℕ) (F G : MvPolynomial (Fin 2) ℂ),
      F.support.card ≤ t → G.support.card ≤ t →
      ∀ p : Fin 2 → ℂ, (∀ i, p i ≠ 0) → eval p F = 0 → eval p G = 0 →
        Module.Finite ℂ (LocalRing F G p) →
        Module.finrank ℂ (LocalRing F G p) ≤ t ^ c

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1904_00702_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_arxiv_1904_00702_c2_R1
