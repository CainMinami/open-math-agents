-- corrects: mo-135954
import Mathlib

/-!
# Differential Equations vs Difference Equations
https://mathoverflow.net/questions/135954

We interpret duality as exact recovery in both directions by sampling the state.
The grid and the discrete evolution law can both be chosen for the equation.
For globally well-posed ODEs the exact time maps work without analyticity.
In general even an arbitrary constraint on the entire sampled sequence cannot
give such a duality. A single continuous planar field admits a nonanalytic
trajectory invisible between two consecutive observations on every grid.
This concerns exact recovery, not numerical approximation or finding just
one compatible interpolant.
-/

namespace OMA.S_mo_135954_c2

def Sol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (y : ℝ → E) : Prop :=
  ∀ t, HasDerivAt y (F t (y t)) t

def Dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (τ : ℕ → ℝ) (D : (ℕ → E) → Prop) : Prop :=
  Set.BijOn (fun y : ℝ → E => y ∘ τ) {y | Sol F y} {u | D u}

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E → E),
      (∀ (s : ℝ) (x : E), ∃! y, Sol F y ∧ y s = x) →
      ∀ τ : ℕ → ℝ, StrictMono τ →
        ∃ G : ℕ → E → E, Dual F τ (fun u => ∀ n, u (n+1) - u n = G n (u n))) ∧
    (∃ F : ℝ → (ℝ × ℝ) → (ℝ × ℝ), Continuous (Function.uncurry F) ∧
      ∀ τ : ℕ → ℝ, StrictMono τ →
        (∀ D, ¬ Dual F τ D) ∧
        ∃ y z, Sol F y ∧ Sol F z ∧ y ∘ τ = z ∘ τ ∧
          y ((τ 0 + τ 1) / 2) ≠ z ((τ 0 + τ 1) / 2) ∧
          ¬ AnalyticOnNhd ℝ y Set.univ) := by sorry

end OMA.S_mo_135954_c2
