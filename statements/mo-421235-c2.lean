-- corrects: mo-421235
import Mathlib

/-!
Sample covariance concentration under strong mixing, MathOverflow 421235.
We use the known population mean. The mixing envelope is in the bounded
observable normalization (four times the usual event alpha suffices).
Only single-time observables are needed, so full past/future mixing suffices.
For summable lag envelopes the double sum is O(T). Taking R = T^(1/3)
gives a vanishing bound for every fixed dimension and positive tolerance.
-/

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_421235_c2

variable {Ω : Type} [MeasurableSpace Ω] {d T : ℕ}

def entry (m x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  (x a - m a) * (x b - m b)

noncomputable def population (μ : Measure Ω) (Z : Ω → Fin d → ℝ) (m : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => ∫ w, entry m (Z w) a b ∂μ

noncomputable def empirical (X : Fin T → Ω → Fin d → ℝ) (m : Fin d → ℝ) (w : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => (∑ i, entry m (X i w) a b) / T

def AlphaBound (μ : Measure Ω) (X : Fin T → Ω → Fin d → ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ (i j : Fin T) (f g : (Fin d → ℝ) → ℝ) (r : ℝ), 0 < r →
    Measurable f → Measurable g → (∀ x, |f x| ≤ r) → (∀ x, |g x| ≤ r) →
    |(∫ w, f (X i w) * g (X j w) ∂μ) -
      (∫ w, f (X i w) ∂μ) * (∫ w, g (X j w) ∂μ)| ≤
      r^2 * α (Nat.dist i.val j.val)

theorem main :
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin d → ℝ) (X : Fin T → Ω → Fin d → ℝ)
    (hT : 0 < T) (hx : ∀ i, Measurable (X i))
    (hlaw : ∀ i, IdentDistrib (X i) Z μ μ)
    (m : Fin d → ℝ) (hm : ∀ a, m a = ∫ w, Z w a ∂μ)
    (hsub : ∀ u : Fin d → ℝ, ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, 1 ≤ p →
      MemLp (fun w => ∑ a, u a * (Z w a - m a)) p μ ∧
      (∫ w, |∑ a, u a * (Z w a - m a)|^p ∂μ) ≤ (K * Real.sqrt p)^p)
    (α : ℕ → ℝ) (hmix : AlphaBound μ X α)
    (R ε : ℝ) (hR : 0 < R) (he : 0 < ε),
    μ.real {w | ∃ a b, ε ≤ |empirical X m w a b - population μ Z m a b|} ≤
      ∑ a, ∑ b, (4 * (∫ w, (entry m (Z w) a b)^2 ∂μ) / (R * ε) +
        4 * R^2 * (∑ i : Fin T, ∑ j : Fin T, α (Nat.dist i.val j.val)) /
          ((T : ℝ) * ε)^2) := by sorry

end OMA.S_mo_421235_c2
