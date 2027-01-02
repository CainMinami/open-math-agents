import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → m % 2 = 0 → ∃ C : ℝ, ∀ N : ℕ, ∀ B : Finset (Fin m → ℕ),
    2 ≤ N → (∀ y ∈ B, ∀ j, y j < N) → 0 < B.card →
    log ((N : ℝ)^m / B.card) + C ≤ 8 * log (log (N : ℝ)) →
    ∃ y ∈ B, ∃ d : ℕ, 0 < d ∧
      ∀ i : Fin m, (fun j ↦ y j + if i = j then d else 0) ∈ B

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → m % 2 = 0 → ∃ C : ℝ, ∀ N : ℕ, ∀ B : Finset (Fin m → ℕ),
    2 ≤ N → (∀ y ∈ B, ∀ j, y j < N) → 0 < B.card →
    log ((N : ℝ)^m / B.card) + C ≤ 8 * log (log (N : ℝ)) →
    ∃ y ∈ B, ∃ d : ℕ, 0 < d ∧
      ∀ i : Fin m, (fun j ↦ y j + if i = j then d else 0) ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
