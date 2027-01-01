import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1

-- Reduction DeterminantalConjecture.determinantal_conjecture.R2.H2.R1.H2.R1 of step DeterminantalConjecture.determinantal_conjecture.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1_H2_R1

open Matrix
open OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Nonempty n → 5 ≤ Fintype.card n →
    ∀ (m : ℕ), 0 < m → ∀ (x : Matrix n n GaussianInt) (a b : n → GaussianInt)
    (t : GaussianInt),
    let K := x - star x
    let D := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + K
    let B := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - K
    ∃ σ : Equiv.Perm n,
      (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
      (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], ¬ Nonempty n → 5 ≤ Fintype.card n →
    ∀ (m : ℕ), 0 < m → ∀ (x : Matrix n n GaussianInt) (a b : n → GaussianInt)
    (t : GaussianInt),
    let K := x - star x
    let D := (m : GaussianInt) • (1 : Matrix n n GaussianInt) + K
    let B := (m : GaussianInt) • (1 : Matrix n n GaussianInt) - K
    ∃ σ : Equiv.Perm n,
      (t * (D * diagonal a * star D + B * diagonal b * star B).det).re ≤
      (t * (D.det * (star D).det) * ∏ i, (a i + b (σ i))).re

theorem main : H1 → H2 →
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1 _inst2
  by_cases hc : Nonempty n
  · exact @h1 n _inst1 _inst2 hc
  · exact @h2 n _inst1 _inst2 hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R2_H2_R1_H2_R1
