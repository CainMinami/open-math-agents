import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R2.H2.R1 of step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H2_R1

open SimpleGraph
open OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (w d : ℕ), Nonempty V → w < d → 2 < G.ecliqueNum → G.ecliqueNum ≤ w → G.emaxDegree ≤ d →
    G.Colorable ((w + d + 2) / 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (w d : ℕ), ¬ Nonempty V → w < d → 2 < G.ecliqueNum → G.ecliqueNum ≤ w → G.emaxDegree ≤ d →
    G.Colorable ((w + d + 2) / 2)

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G w d
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G w d hc
  · exact @h2 V _inst1 G w d hc

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H2_R1
