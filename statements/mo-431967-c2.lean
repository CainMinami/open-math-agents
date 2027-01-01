-- corrects: mo-431967
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniqueness for the double-exponential integral

Source: https://mathoverflow.net/questions/431967 (Paul)

The title asks about [0, π]. The body allows a < b with b > 0.
For every integrable function, we characterize all finite limits at +∞.
Uniqueness for a zero limit holds exactly when a ≥ 0. In particular the
answer to the title is yes. Every a < 0 admits a signed counterexample.

The classification includes real and complex scalars as real Banach spaces.
The scalar action below is ordinary multiplication in the real case.
Using (a,b] instead of (a,b) does not change the Lebesgue integrals or
a.e. assertions. When a ≥ 0 the set (a,0] is empty.
-/

namespace OMA.S_mo_431967_c2

open Real MeasureTheory Set Filter Topology

noncomputable def transform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  ∫ s in Ioc a b, Real.exp (Real.exp (x * s)) • g s

theorem main : ∀ a b : ℝ, a < b → 0 < b →
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
      IntegrableOn f (Ioc a b) → ∀ L : E, Tendsto (transform a b f) atTop (𝓝 L) ↔
        (∀ᵐ t ∂volume.restrict (Ioc (max a 0) b), f t = 0) ∧ L = ∫ t in Ioc a 0, f t) ∧
    ((∀ f : ℝ → ℝ, IntegrableOn f (Ioc a b) → Tendsto (transform a b f) atTop (𝓝 0) →
      ∀ᵐ t ∂volume.restrict (Ioc a b), f t = 0) ↔ 0 ≤ a) := by
  sorry

end OMA.S_mo_431967_c2
