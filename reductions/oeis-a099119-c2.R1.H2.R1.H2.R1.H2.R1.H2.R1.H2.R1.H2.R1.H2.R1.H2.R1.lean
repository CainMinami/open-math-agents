import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (m = 40, r = 20, 3-exponent of c in [6, 12)) at 9.

namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- r = 20, 3-exponent of c in [6, 9). -/
def H1 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 6 ∣ c → ¬ 3 ^ 9 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- r = 20, 3-exponent of c in [9, 12). -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 9 ∣ c → ¬ 3 ^ 12 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 c x hc hcop ha hb hx
  by_cases d : 3 ^ 9 ∣ c
  swap
  · exact h1 c x hc hcop ha d hx
  exact h2 c x hc hcop d hb hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
