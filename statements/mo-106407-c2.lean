-- corrects: mo-106407
import Mathlib

/-!
MathOverflow 106407, Elliptic regularity in L¹.
The proposed general existence fails already for A = -Δ and B = ∂ν on
smooth bounded balls. In an orthonormal boundary frame, for a nonzero
tangential frequency of length t, the symbols are t² + z² and z.
The factorization exhibits the two roots on opposite sides of the real
axis and the boundary symbol does not vanish at the upper root.

We give the necessary compatibility condition and explicitly negate
unconditional existence. Hence no stronger regularity of an existing
solution can be guaranteed for all data under the hypotheses alone.
No sufficiency claim for compatible data is intended.
-/

namespace OMA.S_mo_106407_c2
open MeasureTheory Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def NeumannSymbols : Prop :=
  ∀ t : ℝ, 0 < t →
    ∃ p q : ℂ, 0 < p.im ∧ q.im < 0 ∧
      (∀ z : ℂ, (t : ℂ)^2 + z^2 = (z - p) * (z - q)) ∧ p ≠ 0

variable {n : ℕ}

/-- Integrable representatives of u and its distributional gradient. -/
def SobolevPair (Ω : Set (Space n)) (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  IntegrableOn u Ω volume ∧ IntegrableOn g Ω volume ∧
    ∀ (i : Fin n) (φ : Space n → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, (g x) i * φ x)

/-- Boundary tests are unrestricted, encoding homogeneous Neumann data
without requiring a pointwise trace of the gradient. -/
def HasSolution (Ω : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ∃ (u : Space n → ℝ) (g : Space n → Space n), SobolevPair Ω u g ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ 1 φ →
      (∫ x in Ω, (fderiv ℝ φ x) (g x)) = ∫ x in Ω, f x * φ x

theorem main : NeumannSymbols ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (a : Space n) (r : ℝ), 0 < r →
      let Ω := Metric.ball a r
      (∀ f : Space n → ℝ, IntegrableOn f Ω volume → HasSolution Ω f →
        (∫ x in Ω, f x) = 0) ∧
      ¬ (∀ f : Space n → ℝ, IntegrableOn f Ω volume → HasSolution Ω f) := by sorry

end OMA.S_mo_106407_c2
