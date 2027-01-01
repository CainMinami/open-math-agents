import OMAReductions.R_mo_398280_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (303, 454] at N = 378.
-/

namespace OMA.R_mo_398280_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N : ℕ, 303 < N → N ≤ 378 → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

def H2 : Prop :=
  ∀ N : ℕ, 378 < N → N ≤ 454 → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

theorem main : H1 → H2 → OMA.R_mo_398280_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 N hlo hhi
  by_cases h : N ≤ 378
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_398280_R1_H2_R1_H2_R1_H1_R1_H1_R1
