-- corrects: mo-472093
import Mathlib

/-!
Random solutions to non-Lipschitz ODEs
https://mathoverflow.net/questions/472093

A selection law K is part of the data. It need only satisfy the integral
identity separately at each rational time, with possibly different null sets.
One uniform seed samples a whole trajectory. Almost surely all increments
solve the integral equation simultaneously, and the ODE holds a.e. in time.
The time marginals are the evaluation pushforwards of the selected law.
-/
namespace OMA.S_mo_472093_c2
open MeasureTheory ProbabilityTheory
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev PathSpace (d : ℕ) := C(ℝ, E d)
noncomputable instance pathMeasurableSpace (d : ℕ) : MeasurableSpace (PathSpace d) := borel _
instance pathBorelSpace (d : ℕ) : BorelSpace (PathSpace d) := ⟨rfl⟩

def Sol {d : ℕ} (v : E d → ℝ → E d) (x : E d) (p : PathSpace d) : Prop :=
  p 0 = x ∧
  (∀ a b : ℝ, IntervalIntegrable (fun s => v (p s) s) volume a b ∧
    p b = p a + ∫ s in a..b, v (p s) s) ∧
  (∀ᵐ t : ℝ ∂volume, HasDerivAt (fun s => p s) (v (p t) t) t)

theorem main : ∀ (d : ℕ) (_ : 0 < d) (v : E d → ℝ → E d)
    (K : Kernel (E d) (PathSpace d)) [IsMarkovKernel K],
    (∀ x, ∀ᵐ p ∂K x, LocallyIntegrable (fun s => v (p s) s) volume) →
    (∀ x (q : ℚ), ∀ᵐ p ∂K x, p q = x + ∫ s in (0 : ℝ)..(q : ℝ), v (p s) s) →
    ∃ F : E d → unitInterval → PathSpace d, Measurable (Function.uncurry F) ∧
      ∀ x, Measure.map (F x) volume = K x ∧
        (∀ t : ℝ, Measure.map (fun u => F x u t) volume =
          Measure.map (fun p : PathSpace d => p t) (K x)) ∧
        (∀ᵐ u ∂volume, Sol v x (F x u)) := by sorry
end OMA.S_mo_472093_c2
