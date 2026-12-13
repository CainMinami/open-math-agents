import OMAStatements.S_mo_456764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · have h : ∀ x : ZMod 12, x^2 * (x^2 - 1) = 0 := by decide
    have hz : ((a^2 * (a^2 - 1) : ℤ) : ZMod 12) = 0 := by
      have := h (a : ZMod 12)
      push_cast
      exact this
    have hdvd : (12 : ℤ) ∣ a^2 * (a^2 - 1) := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    have hq : ((a : ℚ)^2 * ((a : ℚ)^2 - 1)) = 12 * (m : ℚ) := by
      have h2 : ((a^2 * (a^2 - 1) : ℤ) : ℚ) = ((12 * m : ℤ) : ℚ) := by rw [hm]
      push_cast at h2
      linarith
    rw [hq]
    rw [show (bernoulli 2 : ℚ) = 6⁻¹ from bernoulli_two]
    ring_nf
  · set_option maxRecDepth 10000 in
    have h : ∀ x : ZMod 120, x^3 * (x^4 - 1) = 0 := by decide
    have hz : ((a^3 * (a^4 - 1) : ℤ) : ZMod 120) = 0 := by
      have := h (a : ZMod 120)
      push_cast
      exact this
    have hdvd : (120 : ℤ) ∣ a^3 * (a^4 - 1) := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨m, hm⟩ := hdvd
    have hq : ((a : ℚ)^3 * ((a : ℚ)^4 - 1)) = 120 * (m : ℚ) := by
      have h2 : ((a^3 * (a^4 - 1) : ℤ) : ℚ) = ((120 * m : ℤ) : ℚ) := by rw [hm]
      push_cast at h2
      linarith
    refine ⟨-m, ?_⟩
    rw [hq]
    rw [show (bernoulli 4 : ℚ) = -1/30 by norm_num [bernoulli, bernoulli']]
    push_cast
    ring_nf
