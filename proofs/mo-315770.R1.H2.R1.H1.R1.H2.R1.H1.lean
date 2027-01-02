import OMAReductions.R_mo_315770_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- A prime power contradicts the first hypothesis. Every other n in this window has a shifted-divisor witness.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H1_R1_H2_R1.H1 := by
  have key : ∀ i : Fin 601, 300 < i.val → ¬ IsPrimePow i.val →
      ∃ d₀ ∈ i.val.divisors, ∃ p < 90, p.Prime ∧ ∃ a < 6,
        p ^ a ∣ d₀ + 1 ∧ ∀ d ∈ i.val.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1 := by
    decide +kernel
  intro n hlo hhi hpow _ _ _
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, _, he⟩ := (isPrimePow_nat_iff n).mp h
    exact False.elim (hpow p k hp he.symm)
  · obtain ⟨d₀, hd, p, -, hp, a, -, h1, h2⟩ := key ⟨n, by omega⟩ hlo h
    exact ⟨d₀, hd, p, a, hp, h1, h2⟩
