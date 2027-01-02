import OMAReductions.R_Erdos19_erdos_19_R1_H1_R2

-- Reduction Erdos19.erdos_19.R1.H1.R2.H2.R1 of step Erdos19.erdos_19.R1.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos19_erdos_19_R1_H1_R2_H2_R1

open Finset
open OMA.R_Erdos19_erdos_19_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))), n % 2 = 0 → 4 < n →
    (∀ A ∈ D, 2 ≤ A.card) →
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ x y : Fin n, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A) →
    (∃ T ∈ D, T.card = 2 ∧ n ≤ ((D.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (D.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ D.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    ∃ P : Fin n → Finset (Finset (Fin n)), (∀ A ∈ D, ∃ i, A ∈ P i) ∧
      ∀ i, ∀ A ∈ P i, ∀ B ∈ P i, A ≠ B → Disjoint A B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))), n % 2 ≠ 0 → 4 < n →
    (∀ A ∈ D, 2 ≤ A.card) →
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ x y : Fin n, x ≠ y → ∃ A ∈ D, x ∈ A ∧ y ∈ A) →
    (∃ T ∈ D, T.card = 2 ∧ n ≤ ((D.erase T).filter fun A => (T ∩ A).Nonempty).card) →
    3 ≤ (D.filter fun A => 3 ≤ A.card).card →
    (¬ ∃ e : Fin n ≃ Fin n, ∀ A ∈ D.image (Finset.map e.toEmbedding),
      3 ≤ A.card → ∃ l r : Fin n, A = Finset.Icc l r) →
    ∃ P : Fin n → Finset (Finset (Fin n)), (∀ A ∈ D, ∃ i, A ∈ P i) ∧
      ∀ i, ∀ A ∈ P i, ∀ B ∈ P i, A ≠ B → Disjoint A B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n D
  by_cases hc : n % 2 = 0
  · exact @h1 n D hc
  · exact @h2 n D hc

end OMA.R_Erdos19_erdos_19_R1_H1_R2_H2_R1
