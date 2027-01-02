import OMAStatements.S_mo_447183

-- Reduction mo-447183.R1 of Finite simple groups of "smooth" order
-- Credit: @adavidzh

namespace OMA.R_mo_447183_R1
open OMA.S_mo_447183

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ (G : Type) [Group G] [Fintype G], IsSimpleGroup G →
    N < Fintype.card G →
    (∃ n : ℕ, Nonempty (G ≃* alternatingGroup (Fin n))) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ Real.logb 2 (Fintype.card G) < p

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ (G : Type) [Group G] [Fintype G], IsSimpleGroup G →
    N < Fintype.card G →
    (∃ n : ℕ, Nonempty (G ≃* alternatingGroup (Fin n))) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ Real.logb 2 (Fintype.card G) < p

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_447183.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_mo_447183_R1
