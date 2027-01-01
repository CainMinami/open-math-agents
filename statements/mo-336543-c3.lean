-- corrects: mo-336543-c2
import Mathlib

/-!
The question at https://mathoverflow.net/questions/336543 asks for a condition on an arbitrary
real function that ensures independence for every configuration with no two points on the
same positive ray. Opposite rays are allowed. The comments also discuss the case in which
all proportional pairs are excluded.

The criterion in this edition uses finite differences. Every nontrivial combination of
the profiles on two opposite rays, (a φ(z) + b φ(-r z)) with (r>0), must have no
identically vanishing order of forward differences valid for all steps. With proportional
pairs excluded, the criterion applies to (φ) itself. If the zero point is allowed, as
in the literal hypothesis, the additional necessary and sufficient condition is (φ(0) ≠ 0).

The general criteria extend the continuous, pairwise non-proportional case in mo-336543-c2.
The three test cases retain the conclusion from mo-336543-c2 with witnesses using nonzero
points.
-/

namespace OMA.S_mo_336543_c3

/-- A common order of forward differences vanishes for all steps and base points. -/
def FiniteDifferencePolynomial (f : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∀ h : ℝ, (fwdDiff h)^[m] f = 0

def NoPositiveMultiple {ι : Type*} {d : ℕ} (x : ι → Fin d → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a : ℝ, 0 < a → x i ≠ a • x j

def NonProportional {ι : Type*} {d : ℕ} (x : ι → Fin d → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a : ℝ, x i ≠ a • x j

def pairing {d : ℕ} (w x : Fin d → ℝ) : ℝ :=
  ∑ k, w k * x k

def ridge {ι : Type*} {d : ℕ} (φ : ℝ → ℝ) (x : ι → Fin d → ℝ) :
    ι → (Fin d → ℝ) → ℝ :=
  fun i w => φ (pairing w (x i))

def IndependentOnRays (φ : ℝ → ℝ) : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ), (∀ i, x i ≠ 0) → NoPositiveMultiple x →
    LinearIndependent ℝ (ridge φ x)

def IndependentIncludingZero (φ : ℝ → ℝ) : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ), NoPositiveMultiple x →
    LinearIndependent ℝ (ridge φ x)

def IndependentOnLines (φ : ℝ → ℝ) : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ), (∀ i, x i ≠ 0) → NonProportional x →
    LinearIndependent ℝ (ridge φ x)

def OppositeRayCriterion (φ : ℝ → ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    ¬ FiniteDifferencePolynomial (fun z => a * φ z + b * φ (-r * z))

def FailsOnNonzeroRays (φ : ℝ → ℝ) : Prop :=
  ∃ (n d : ℕ) (x : Fin n → Fin d → ℝ), (∀ i, x i ≠ 0) ∧ NoPositiveMultiple x ∧
    ¬ LinearIndependent ℝ (ridge φ x)

theorem main :
    (∀ φ, IndependentOnRays φ ↔ OppositeRayCriterion φ) ∧
    (∀ φ, IndependentIncludingZero φ ↔ φ 0 ≠ 0 ∧ OppositeRayCriterion φ) ∧
    (∀ φ, IndependentOnLines φ ↔ ¬ FiniteDifferencePolynomial φ) ∧
    FailsOnNonzeroRays (fun z => Real.log (1 + Real.exp z)) ∧
    FailsOnNonzeroRays (fun z => max 0 z) ∧
    FailsOnNonzeroRays (fun z => 1 / (1 + Real.exp (-z))) := by
  sorry

end OMA.S_mo_336543_c3
