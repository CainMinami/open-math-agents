import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1

-- Reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R1.H3.R1.H2.R1 of step CasasAlvero.casas_alvero_conjecture.R1.H1.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1_H2_R1

open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K), Nonempty K → 5 ≤ s.card →
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (¬ s.Nodup ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K), ¬ Nonempty K → 5 ≤ s.card →
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (¬ s.Nodup ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

theorem main : H1 → H2 →
    OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 s
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 s hc
  · exact @h2 K _inst1 _inst2 s hc

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1_H2_R1
