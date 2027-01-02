import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (m = 40, r = 10) by the exponent of 3 in c into [0,6), [6,12), [12,18), [18,19)
-- (3 ^ 19 does not divide 39!).

namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- r = 10, 3-exponent of c in [0, 6). -/
def H1 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    ¬ 3 ^ 6 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- r = 10, 3-exponent of c in [6, 12). -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 6 ∣ c → ¬ 3 ^ 12 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- r = 10, 3-exponent of c in [12, 18). -/
def H3 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 12 ∣ c → ¬ 3 ^ 18 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- r = 10, 3-exponent of c equal to 18. -/
def H4 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 18 ∣ c → ¬ 3 ^ 19 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

theorem not_dvd19 : ¬ 3 ^ 19 ∣ (40-1).factorial := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c x hc hcop hx
  by_cases d6 : 3 ^ 6 ∣ c
  swap
  · exact h1 c x hc hcop d6 hx
  by_cases d12 : 3 ^ 12 ∣ c
  swap
  · exact h2 c x hc hcop d6 d12 hx
  by_cases d18 : 3 ^ 18 ∣ c
  swap
  · exact h3 c x hc hcop d12 d18 hx
  exact h4 c x hc hcop d18 (fun h => not_dvd19 (dvd_trans h hc)) hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
