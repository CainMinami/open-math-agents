import OMAReductions.R_oeis_a259783_R1

namespace OMA.R_oeis_a259783_R1_H2_R1

open OMA.S_oeis_a259783

/-- Parity obstruction via `BoundedDisplacementParity.catalogue_parity`: no candidate rational
recurrence vector `t : Fin r → ℚ` (`88 ≤ r < 92890`) with all numerators even (`(t j).num % 2 = 0`)
can agree across the initial window `n < 92890`. -/
def H1 : Prop :=
  ∀ r : ℕ, 88 ≤ r → r < 92890 → ∀ t : Fin r → ℚ,
    (∀ j : Fin r, (t j).num % 2 = 0) →
    ∃ n < 92890, (sequence (n + 1 + r) : ℚ) ≠ ∑ j : Fin r, t j * sequence (n + 1 + j.val)

/-- Remaining finite obstruction restricted to recurrence vectors having at least one odd numerator. -/
def H2 : Prop :=
  ∀ r : ℕ, 88 ≤ r → r < 92890 → ∀ t : Fin r → ℚ,
    (∃ j : Fin r, (t j).num % 2 ≠ 0) →
    ∃ n < 92890, (sequence (n + 1 + r) : ℚ) ≠ ∑ j : Fin r, t j * sequence (n + 1 + j.val)

theorem main : H1 → H2 → OMA.R_oeis_a259783_R1.H2 := by
  intro h1 h2 r hr1 hr2 t
  by_cases heven : ∀ j : Fin r, (t j).num % 2 = 0
  · exact h1 r hr1 hr2 t heven
  · push Not at heven
    exact h2 r hr1 hr2 t heven

end OMA.R_oeis_a259783_R1_H2_R1
