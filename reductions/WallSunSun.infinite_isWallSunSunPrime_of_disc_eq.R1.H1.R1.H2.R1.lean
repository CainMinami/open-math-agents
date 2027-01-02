import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1

-- Reduction WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H1.R1.H2.R1 of step WallSunSun.infinite_isWallSunSunPrime_of_disc_eq.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1

open scoped NumberField
open OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (d A e : ℤ), d < 0 → 2≤d → Squarefree d → d ≡ 1 [ZMOD 4] →
    (e=1 ∨ e= -1) → 3≤A^2-2*e → (∃ r : ℚ, (A:ℚ)^2-4*(e:ℚ)=(d:ℚ)*r^2) →
    {p : ℕ | IsLucasWieferichPrime A e p}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (d A e : ℤ), ¬ (d < 0) → 2≤d → Squarefree d → d ≡ 1 [ZMOD 4] →
    (e=1 ∨ e= -1) → 3≤A^2-2*e → (∃ r : ℚ, (A:ℚ)^2-4*(e:ℚ)=(d:ℚ)*r^2) →
    {p : ℕ | IsLucasWieferichPrime A e p}.Infinite

theorem main : H1 → H2 →
    OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d A e
  by_cases hc : d < 0
  · exact @h1 d A e hc
  · exact @h2 d A e hc

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1_H2_R1
