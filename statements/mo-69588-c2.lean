-- corrects: mo-69588
import Mathlib

/-!
# Number of real solutions of a random equation
Source https://mathoverflow.net/questions/69588

An exact limit formula for the law and mean in every positive dimension.
The finite terms use only Gaussian probabilities of polyhedra in a single
row space. For fixed radius and separation scale m, test finite families
of rational k-tuples at precision l. Take the supremum over families
before sending the tolerance to zero, and only then relax the separation.
The tails determine all masses, including any mass at infinity. We use
extended counts and nonnegative integrals so no finiteness is assumed.
-/

namespace OMA.S_mo_69588_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Vec n
abbrev Grid (n k : ℕ) := Fin k → Fin n → ℚ

def rowLaw (n : ℕ) (σ : ℝ) : Measure (Vec n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 (Real.toNNReal (σ ^ 2 / (n : ℝ)))

def matrixLaw (n : ℕ) (σ : ℝ) : Measure (Mat n) :=
  Measure.pi fun _ : Fin n => rowLaw n σ

def residual {n : ℕ} (i : Fin n) (r x : Vec n) : ℝ :=
  -x i + ∑ j, r j * Real.arctan (x j)

def solutionCount {n : ℕ} (J : Mat n) : ℕ∞ :=
  {x : Vec n | ∀ i, residual i (J i) x = 0}.encard

def tol (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

def points {n k : ℕ} (q : Grid n k) : Fin k → Vec n :=
  fun a j => (q a j : ℝ)

/-- A finite intersection of open slabs, empty for an inadmissible tuple. -/
def region {n k : ℕ} (m l : ℕ) (q : Grid n k) (i : Fin n) : Set (Vec n) :=
  {r | ‖points q‖ < (m : ℝ) ∧
       (∀ a b, a ≠ b → tol m < dist (points q a) (points q b)) ∧
       ∀ a, |residual i r (points q a)| < tol l}

/-- Inclusion-exclusion with one independent Gaussian integral per row. -/
def finiteProb {n k : ℕ} (σ : ℝ) (m l : ℕ) (F : Finset (Grid n k)) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ U ∈ F.powerset with U.Nonempty,
    (-1 : ℝ) ^ (U.card + 1) *
      ∏ i : Fin n, (rowLaw n σ).real (⋂ q ∈ U, region m l q i))

def tailFormula (n : ℕ) (σ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨅ l : ℕ, ⨆ F : Finset (Grid n k), finiteProb σ m l F

theorem main : ∀ (n : ℕ), 0 < n → ∀ σ : ℝ,
    Measurable (fun J : Mat n => (solutionCount J : ℝ≥0∞)) ∧
    (∀ k : ℕ, matrixLaw n σ {J | (k : ℕ∞) ≤ solutionCount J} = tailFormula n σ k) ∧
    (∫⁻ J, (solutionCount J : ℝ≥0∞) ∂matrixLaw n σ) =
      ∑' k : ℕ, tailFormula n σ (k + 1) := by sorry

end
end OMA.S_mo_69588_c2
