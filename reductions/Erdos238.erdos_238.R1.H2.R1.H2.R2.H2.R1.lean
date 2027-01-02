import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1_H2_R2

-- Reduction Erdos238.erdos_238.R1.H2.R1.H2.R2.H2.R1 of step Erdos238.erdos_238.R1.H2.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2_H2_R1

open Filter Finset
open scoped Classical Topology
open OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (a c : ℕ), a % 2 = 0 → 0 < a → 2 ≤ c → ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ,
    Real.exp L - (∑ j ∈ range (2 * m + 2), L ^ j / j.factorial) < Real.exp (-L) / 2 →
    Real.exp (-L) / 2 ≤ Real.exp L - (∑ j ∈ range (2 * m), L ^ j / j.factorial) →
    ∀ᶠ N : ℕ in atTop,
      let T := min (N / 4) (a * (Nat.log 2 (N + 1) + 1) ^ 2)
      let U := Ico (N / 2) (N - T)
      let X := fun u : ℕ => ((Icc u (u + T)).filter (fun p => p.Prime ∧
        ∃ q ∈ Icc u (u + T), q.Prime ∧ p < q ∧ q - p ≤ c)).card
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧
        (∑ j ∈ range (2 * m + 2), max
          ((-t) ^ j / j.factorial * (U.card : ℝ) -
            (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ)) 0) ≤
        Real.exp (-L) / 4 * (U.card : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a c : ℕ), a % 2 ≠ 0 → 0 < a → 2 ≤ c → ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ,
    Real.exp L - (∑ j ∈ range (2 * m + 2), L ^ j / j.factorial) < Real.exp (-L) / 2 →
    Real.exp (-L) / 2 ≤ Real.exp L - (∑ j ∈ range (2 * m), L ^ j / j.factorial) →
    ∀ᶠ N : ℕ in atTop,
      let T := min (N / 4) (a * (Nat.log 2 (N + 1) + 1) ^ 2)
      let U := Ico (N / 2) (N - T)
      let X := fun u : ℕ => ((Icc u (u + T)).filter (fun p => p.Prime ∧
        ∃ q ∈ Icc u (u + T), q.Prime ∧ p < q ∧ q - p ≤ c)).card
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ L ∧
        (∑ j ∈ range (2 * m + 2), max
          ((-t) ^ j / j.factorial * (U.card : ℝ) -
            (-1 : ℝ) ^ j * ∑ u ∈ U, ((X u).choose j : ℝ)) 0) ≤
        Real.exp (-L) / 4 * (U.card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a c
  by_cases hc : a % 2 = 0
  · exact @h1 a c hc
  · exact @h2 a c hc

end OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R2_H2_R1
