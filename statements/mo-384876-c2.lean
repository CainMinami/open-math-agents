-- corrects: mo-384876
import Mathlib

/-! Martin boundary extension criterion for https://mathoverflow.net/questions/384876.
The full Martin compactification is the closure of the normalized Green columns
together with the point indicators (which retain the discrete topology).
The boundary is its complement of the embedded vertices. -/
namespace OMA.S_mo_384876_c2
open Set
open scoped ENNReal

structure Walk (X : Type) where
  base : X
  p : X → X → ℝ≥0∞
  stochastic : ∀ x, ∑' y, p x y = 1

noncomputable def step {X} (w : Walk X) : ℕ → X → X → ℝ≥0∞
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n+1, x, y => ∑' z, step w n x z * w.p z y

noncomputable def green {X} (w : Walk X) (x y : X) := ∑' n, step w n x y

noncomputable def coords {X} (w : Walk X) (y : X) : X ⊕ X → ℝ := by
  classical
  exact Sum.elim (fun x => (green w x y).toReal / (green w w.base y).toReal)
    (fun x => if x = y then 1 else 0)

abbrev Martin {X} (w : Walk X) := ↥(closure (range (coords w)))

noncomputable def vertex {X} (w : Walk X) (x : X) : Martin w :=
  ⟨coords w x, subset_closure (mem_range_self x)⟩

theorem main : ∀ (X Y : Type) [Countable X] [Countable Y] [MetricSpace X] [DiscreteTopology X]
    [MetricSpace Y] [DiscreteTopology Y] (a : Walk X) (b : Walk Y),
    (∀ x y, ∃ n, 0 < step a n x y) → (∀ x y, green a x y < ⊤) →
    (∀ x y, ∃ n, 0 < step b n x y) → (∀ x y, green b x y < ⊤) →
    ∀ f : X → Y,
    (∃ F : Martin a → Martin b, Continuous F ∧ (∀ x, F (vertex a x) = vertex b (f x)) ∧
      MapsTo F (range (vertex a))ᶜ (range (vertex b))ᶜ) ↔
    @UniformContinuous X Y (UniformSpace.comap (coords a) inferInstance)
      (UniformSpace.comap (coords b) inferInstance) f ∧
    ∀ y, (f ⁻¹' {y}).Finite := by sorry
end OMA.S_mo_384876_c2
