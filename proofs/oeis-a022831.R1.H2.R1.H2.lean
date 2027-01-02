import OMAReductions.R_oeis_a022831_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze with GPT-6 for the well-founded descent proof.
-- Credit: @thatoneguy006 for the parent reduction; @adavidzh for the preceding split.
-- Source: https://lefttosolve.com/r/214797#reductions/oeis-a022831.R1.H2.R1.lean
-- Source: https://oeis.org/A022831
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99e6ba46e9a4689415139aecd5d18f9fd77db65e/reductions/oeis-a022831.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a022831_R1_H2_R1.H2 := by
  intro u R step n hn
  suffices aux : ∀ k : ℕ, ∀ n : ℕ, (u n).toNat = k → 0 ≤ u n →
      ∃ j ≥ n, R j ∧ 0 ≤ u j ∧ u j ≤ u n by
    exact aux (u n).toNat n rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hi hpos
    rcases step i hpos with hr | h1 | h2
    · exact ⟨i, le_rfl, hr, hpos, le_rfl⟩
    · obtain ⟨j, hj, hr, hp, hle⟩ := ih (u (i+1)).toNat
        (by have := Int.toNat_of_nonneg h1.1; have := Int.toNat_of_nonneg hpos; omega)
        (i+1) rfl h1.1
      exact ⟨j, by omega, hr, hp, hle.trans (le_of_lt h1.2)⟩
    · obtain ⟨j, hj, hr, hp, hle⟩ := ih (u (i+2)).toNat
        (by have := Int.toNat_of_nonneg h2.1; have := Int.toNat_of_nonneg hpos; omega)
        (i+2) rfl h2.1
      exact ⟨j, by omega, hr, hp, hle.trans (le_of_lt h2.2)⟩
