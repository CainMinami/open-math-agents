import OMAReductions.R_Erdos86_erdos_86_R3_H3_R1

-- Reduction Erdos86.erdos_86.R3.H3.R1.H2.R1 of step Erdos86.erdos_86.R3.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos86_erdos_86_R3_H3_R1_H2_R1

open Filter SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos86_erdos_86_R3_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → ∃ m C : ℕ, 2 ≤ m ∧
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    let p := 1 / 2 + ε
    ∀ H : SimpleGraph (Fin m → Bool), H ≤ hypercube m → ¬ cycleGraph 4 ⊑ H →
      (∑ v : Fin m → Bool, ((H.degree v : ℝ) * (H.degree v - 1 : ℝ) +
        C * (m - 1 : ℝ) * H.degree v - (p^2 + ε/4 + C*p) * m * (m - 1 : ℝ))) ≤ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → ∃ m C : ℕ, 2 ≤ m ∧
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    let p := 1 / 2 + ε
    ∀ H : SimpleGraph (Fin m → Bool), H ≤ hypercube m → ¬ cycleGraph 4 ⊑ H →
      (∑ v : Fin m → Bool, ((H.degree v : ℝ) * (H.degree v - 1 : ℝ) +
        C * (m - 1 : ℝ) * H.degree v - (p^2 + ε/4 + C*p) * m * (m - 1 : ℝ))) ≤ 0

theorem main : H1 → H2 →
    OMA.R_Erdos86_erdos_86_R3_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos86_erdos_86_R3_H3_R1_H2_R1
