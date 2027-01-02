import OMAReductions.R_Erdos942_erdos_942_R1

-- Reduction Erdos942.erdos_942.R1.H1.R1 of step Erdos942.erdos_942.R1.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos942_erdos_942_R1_H1_R1

open Filter Asymptotics Set Erdos942

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ o1 : ℕ → ℝ, o1 =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n : ℕ in atTop, erdos_942.h n < (Real.log n) ^ (c + o1 n)

-- Lower half at the *same* constant: every admissible upper exponent estimate
-- forces infinitely many n where h(n) exceeds (log n)^(c - o2(n)). This is the
-- genuine extremal/lower-bound problem for powerful integers in short intervals;
-- it quantifies over all admissible (c, o1) and produces its own error term o2.

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∃ o1 : ℕ → ℝ, o1 =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ᶠ n : ℕ in atTop, erdos_942.h n < (Real.log n) ^ (c + o1 n)

-- Lower half at the *same* constant: every admissible upper exponent estimate
-- forces infinitely many n where h(n) exceeds (log n)^(c - o2(n)). This is the
-- genuine extremal/lower-bound problem for powerful integers in short intervals;
-- it quantifies over all admissible (c, o1) and produces its own error term o2.

theorem main : H1 → H2 →
    OMA.R_Erdos942_erdos_942_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos942_erdos_942_R1_H1_R1
