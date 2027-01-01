-- corrects: mo-207382
import Mathlib

/-!
For MathOverflow 207382, take an (r+s) by q matrix, orienting the longer
dimension as the columns for the strongest bound. Only an upper energy
bound on individual design coordinates is needed, allowing arbitrary
correlations and even nonidentifiability. The noise is iid Gaussian
with standard deviation σ and C is its joint normalizing constant.
-/
namespace OMA.S_mo_207382_c2
open MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Row (r s : ℕ) := Fin r ⊕ Fin s
abbrev Mat (r s q : ℕ) := Matrix (Row r s) (Fin q) ℝ
abbrev Obs (n : ℕ) := Fin n → ℝ

variable {n r s q : ℕ}

def signal (X : Fin n → Mat r s q) (B : Mat r s q) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, X k i j * B i j

def density (σ C : ℝ) (m y : Obs n) : ℝ :=
  C * Real.exp (-(∑ k, (y k - m k)^2) / (2 * σ^2))

def risk (X : Fin n → Mat r s q) (σ C : ℝ) (T : Obs n → Mat r s q)
    (B : Mat r s q) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((∑ i, ∑ j, (T y i j - B i j)^2) *
    density σ C (signal X B) y)

/-- A minimax lower bound for squared Frobenius loss in Gaussian trace regression. -/
theorem main : ∀ {n r s q : ℕ} (_hn : 0 < n)
    (X : Fin n → Mat r s q)
    (_hX : ∀ i j, ∑ k, (X k i j)^2 ≤ (n : ℝ))
    (σ C : ℝ) (_hσ : 0 < σ) (_hC : 0 < C)
    (_norm : ∀ m : Obs n, (∫⁻ y, ENNReal.ofReal (density σ C m y)) = 1)
    (T : Obs n → Mat r s q) (_hT : ∀ i j, Measurable fun y => T y i j),
    ∃ B : Mat r s q, B.rank ≤ r ∧
      ENNReal.ofReal (σ^2 * r * q / (16 * n)) ≤ risk X σ C T B := by sorry

end
end OMA.S_mo_207382_c2
