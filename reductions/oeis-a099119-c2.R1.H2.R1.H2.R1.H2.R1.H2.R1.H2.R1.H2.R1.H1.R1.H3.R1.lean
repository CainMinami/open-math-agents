import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3 (m = 40, r = 10, 3-exponent of c in [12, 18)) at 15.

namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-- r = 10, 3-exponent of c in [12, 15). -/
def H1 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 12 ∣ c → ¬ 3 ^ 15 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- r = 10, 3-exponent of c in [15, 18). -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 15 ∣ c → ¬ 3 ^ 18 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 c x hc hcop ha hb hx
  by_cases d : 3 ^ 15 ∣ c
  swap
  · exact h1 c x hc hcop ha d hx
  exact h2 c x hc hcop d hb hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
