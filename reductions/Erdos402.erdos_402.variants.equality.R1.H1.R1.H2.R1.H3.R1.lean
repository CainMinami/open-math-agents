import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1

/-!
Split H3 at y = 0.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ y : ℝ, y ≤ 0 → 468991632 ≤ y → y ≤ 10726905041 →
    ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*(Real.log y)^2 ≤ (1/5000)*y

def H2 : Prop :=
  ∀ y : ℝ, 0 < y → 468991632 ≤ y → y ≤ 10726905041 →
    ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*(Real.log y)^2 ≤ (1/5000)*y

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 y
  rcases le_or_gt y 0 with hle | hgt
  · exact h1 y hle
  · exact h2 y hgt

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1
