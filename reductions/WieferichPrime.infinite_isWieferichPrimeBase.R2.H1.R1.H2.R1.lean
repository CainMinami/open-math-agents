import OMAReductions.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

-- Reduction WieferichPrime.infinite_isWieferichPrimeBase.R2.H1.R1.H2.R1 of step WieferichPrime.infinite_isWieferichPrimeBase.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1

open Filter Topology
open OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ) (ε δ : ℝ), N % 2 = 0 → 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ) (ε δ : ℝ), N % 2 ≠ 0 → 0 < ε → 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s ≤ 1 + δ ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ N < p) →
        ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, p.Prime ∧ N < p) ∧
          ∀ c : ℝ, Tendsto (fun t : ℝ => (t-1) *
            ∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^t else 0)
            (𝓝[>] 1) (𝓝 c) →
            (∑' q : ℕ, if q.Prime ∧ (∀ p ∈ T, ¬ IsWieferichPrimeBase q p)
              then Real.log q / (q : ℝ)^s else 0) ≤ ε + c/(s-1)

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

theorem main : H1 → H2 →
    OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N ε δ
  by_cases hc : N % 2 = 0
  · exact @h1 N ε δ hc
  · exact @h2 N ε δ hc

end OMA.R_WieferichPrime_infinite_isWieferichPrimeBase_R2_H1_R1_H2_R1
