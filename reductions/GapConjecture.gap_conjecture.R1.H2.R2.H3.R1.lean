import OMAReductions.R_GapConjecture_gap_conjecture_R1_H2_R2

-- Reduction GapConjecture.gap_conjecture.R1.H2.R2.H3.R1 of step GapConjecture.gap_conjecture.R1.H2.R2.H3
-- Credit: @adavidzh


namespace OMA.R_GapConjecture_gap_conjecture_R1_H2_R2_H3_R1

open Filter GromovPolynomialGrowth
open OMA.R_GapConjecture_gap_conjecture_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Nonempty G → S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsVirtuallyNilpotent (G ⧸ N)) →
    ¬ (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), ¬ Nonempty G → S.Finite → Subgroup.closure S = ⊤ →
    HasSuperPolynomialGrowth G →
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsVirtuallyNilpotent (G ⧸ N)) →
    ¬ (∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)) →
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)

theorem main : H1 → H2 →
    OMA.R_GapConjecture_gap_conjecture_R1_H2_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 S
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 S hc
  · exact @h2 G _inst1 S hc

end OMA.R_GapConjecture_gap_conjecture_R1_H2_R2_H3_R1
