-- corrects: mo-332122-c2
import Mathlib

/-!
Original source: https://mathoverflow.net/questions/332122

This statement extends mo-332122-c2, which formalized the periodic Sobolev space
H^1_T(R^n) via coordinatewise T-periodic C^1 approximation (PeriodicH1) and stated
the Gagliardo-Nirenberg inequality only for n >= 2 at the single exponent
r = 2n/(n-1) (theta = 1/2).

Here we reuse the coordinatewise T-periodic H^1_T(R^n) setup from mo-332122-c2
and state the complete family of periodic Gagliardo-Nirenberg interpolation
inequalities across all dimensions n >= 1 and the full admissible range of
exponents r:
  - n = 1: 2 <= r <= infinity,
  - n = 2: 2 <= r < infinity,
  - n >= 3: 2 <= r <= 2n/(n - 2),
with interpolation exponent theta = n * (1/2 - 1/r), Euclidean gradient L^2 norm,
and H^1 norm (||u||_2^2 + ||grad u||_2^2)^(1/2). The theorem gives, with a finite
constant C depending only on n and r (independent of T > 0):
  1. the sharp T-scaled periodic Gagliardo-Nirenberg inequality,
  2. the product-of-powers H^1-norm Gagliardo-Nirenberg inequality, and
  3. the homogeneous Gagliardo-Nirenberg inequality for mean-zero periodic functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_332122_c3

abbrev X (n : ℕ) := Fin n → ℝ

def Periodic {n : ℕ} {F : Type} (T : ℝ) (f : X n → F) : Prop :=
  ∀ (k : Fin n → ℤ) (x : X n), f (x + fun i => (k i : ℝ) * T) = f x

noncomputable def cell (n : ℕ) (T : ℝ) : Measure (X n) :=
  volume.restrict (Set.Icc 0 (fun _ => T))

def PeriodicH1 {n : ℕ} (T : ℝ) (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ) : Prop :=
  Periodic T u ∧ Periodic T D ∧ MemLp u 2 (cell n T) ∧ MemLp D 2 (cell n T) ∧
  ∃ v : ℕ → X n → ℂ, (∀ j, ContDiff ℝ 1 (v j)) ∧ (∀ j, Periodic T (v j)) ∧
    Tendsto (fun j => eLpNorm (v j - u) 2 (cell n T)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fderiv ℝ (v j) - D) 2 (cell n T)) atTop (𝓝 0)

noncomputable def gradVec {n : ℕ} (L : X n →L[ℝ] ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => L (Pi.single i 1))

noncomputable def gradL2Norm {n : ℕ} (T : ℝ) (D : X n → X n →L[ℝ] ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x => gradVec (D x)) 2 (cell n T)

noncomputable def h1Norm {n : ℕ} (T : ℝ) (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ) : ℝ≥0∞ :=
  (eLpNorm u 2 (cell n T) ^ 2 + gradL2Norm T D ^ 2) ^ (1 / 2 : ℝ)

def AdmissibleExp (n : ℕ) (r : ℝ≥0∞) : Prop :=
  2 ≤ r ∧
    (n = 1 ∨
    (n = 2 ∧ r < ∞) ∨
    (3 ≤ n ∧ r ≤ ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))))

noncomputable def gnTheta (n : ℕ) (r : ℝ≥0∞) : ℝ :=
  (n : ℝ) * (1 / 2 - (r⁻¹).toReal)

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ≥0∞), AdmissibleExp n r →
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (T : ℝ), 0 < T →
    ∀ (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ), PeriodicH1 T u D →
      let θ := gnTheta n r
      (eLpNorm u r (cell n T) ≤
        C * (gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ) +
          (ENNReal.ofReal T) ^ (-θ) * eLpNorm u 2 (cell n T))) ∧
      (eLpNorm u r (cell n T) ≤
        C * (1 + (ENNReal.ofReal T) ^ (-θ)) *
          eLpNorm u 2 (cell n T) ^ (1 - θ) * h1Norm T u D ^ θ) ∧
      ((∫ x, u x ∂cell n T = 0) →
        eLpNorm u r (cell n T) ≤
          C * gradL2Norm T D ^ θ * eLpNorm u 2 (cell n T) ^ (1 - θ)) := by sorry

end OMA.S_mo_332122_c3
