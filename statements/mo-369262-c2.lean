-- corrects: mo-369262
import Mathlib

namespace OMA.S_mo_369262_c2

open MeasureTheory

noncomputable def path {Ω : Type} (f : ℝ → ℝ) (ξ : ℕ → Ω → ℝ) (x : ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => x
  | n + 1, ω => path f ξ x n ω - deriv f (path f ξ x n ω) + ξ n ω

def Concentrates {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ℕ → Ω → ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (x : ℝ) (T : ℕ), 0 < T → ∀ l : ℝ, 0 < l →
    μ.real {ω | C * Real.sqrt (l + T + |x - m|^2) < |path f ξ x T ω - m|} ≤
      D * T * Real.exp (-(l^2) / T)

def NoiseTail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : ℕ → Ω → ℝ) : Prop :=
  ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ l : ℝ, 0 < l →
    μ.real {ω | K * Real.sqrt (l + 1) < |ξ 0 ω|} ≤ D * Real.exp (-(l^2))

/-- MathOverflow 369262, real-valued recursion. With no topology or prior specified
on objectives, we give regimes of validity and failure. For noise with common
absolute-value law (arbitrary dependence), radial contractions have the requested
bound exactly for a quartic exponential noise tail. Uniformly expanding updates
fail even without a common law. In particular the two regimes cover every positive
quadratic curvature except the stability boundary 2.
https://mathoverflow.net/questions/369262 -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ξ : ℕ → Ω → ℝ), (∀ n, Measurable (ξ n)) →
    ((∀ (f : ℝ → ℝ) (m : ℝ), Differentiable ℝ f → IsMinOn f Set.univ m →
      (∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, |x - deriv f x - m| ≤ q * |x - m|) →
      (∀ (n : ℕ) (r : ℝ), μ.real {ω | r < |ξ n ω|} = μ.real {ω | r < |ξ 0 ω|}) →
      (Concentrates μ ξ f m ↔ NoiseTail μ ξ)) ∧
    (∀ (f : ℝ → ℝ) (m : ℝ), Differentiable ℝ f → IsMinOn f Set.univ m →
      (∃ q : ℝ, 1 < q ∧ ∀ x y, q * |x - y| ≤ |(x - deriv f x) - (y - deriv f y)|) →
      ¬ Concentrates μ ξ f m) ∧
    (∀ (a m : ℝ), 0 < a → a ≠ 2 →
      (∀ (n : ℕ) (r : ℝ), μ.real {ω | r < |ξ n ω|} = μ.real {ω | r < |ξ 0 ω|}) →
      let f := fun x : ℝ => a / 2 * (x - m)^2
      IsMinOn f Set.univ m ∧ (Concentrates μ ξ f m ↔ a < 2 ∧ NoiseTail μ ξ))) := by
  sorry

end OMA.S_mo_369262_c2
