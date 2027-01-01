import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i})) →
      (log N) ^ 4 ≤ (q : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → k % 2 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (q : ℕ) (c : ℕ → Fin q),
      (∀ i, ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = i})) →
      (log N) ^ 4 ≤ (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H2_R1_H2_R1
