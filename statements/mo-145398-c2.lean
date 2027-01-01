-- corrects: mo-145398
import Mathlib

/-!
# Characterising sets on which two probability measures coincide

MathOverflow 145398. We give a finite feasibility criterion for arbitrary measurable
spaces, hence also for countably generated ones. Choose positive separation margins
outside D and error budgets tending to zero for each disjoint sequence. With these
choices fixed, every finite list of tests must be feasible. Each list involves only
finitely many real coordinates in [-1,1], and may use a different assignment.
No additivity or consistency between these assignments is required.
-/

namespace OMA.S_mo_145398_c2

open MeasureTheory Filter
open scoped Function

variable {Ω : Type} [MeasurableSpace Ω]

abbrev Series (Ω : Type) [MeasurableSpace Ω] :=
  {f : ℕ → Set Ω // (∀ n, MeasurableSet (f n)) ∧ Pairwise (Disjoint on f)}

abbrev Test (Ω : Type) [MeasurableSpace Ω] :=
  Set Ω ⊕ (Series Ω × Finset ℕ)

noncomputable def passes (D : MeasurableSpace.DynkinSystem Ω) (gap : Set Ω → ℝ)
    (err : Series Ω → Finset ℕ → ℝ) (x : Set Ω → ℝ) : Test Ω → Prop
  | .inl A => ((D.Has A ∨ ¬ MeasurableSet A) → x A = 0) ∧
      (MeasurableSet A → ¬ D.Has A → gap A ≤ |x A|)
  | .inr (f, s) => dist (∑ i ∈ s, x (f.val i)) (x (⋃ i, f.val i)) ≤ err f s

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (D : MeasurableSpace.DynkinSystem Ω),
    (∀ A, D.Has A → MeasurableSet A) →
    ((∃ μ ν : Measure Ω, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∀ A, D.Has A ↔ MeasurableSet A ∧ μ A = ν A) ↔
      Nonempty Ω ∧ ∃ (gap : Set Ω → ℝ) (err : Series Ω → Finset ℕ → ℝ),
        (∀ A, MeasurableSet A → ¬ D.Has A → 0 < gap A) ∧
        (∀ f, Tendsto (err f) atTop (nhds 0)) ∧
        ∀ L : Finset (Test Ω), ∃ x ∈ Set.Icc (fun _ : Set Ω => (-1 : ℝ)) (fun _ => 1),
          ∀ t ∈ L, passes D gap err x t) := by
  sorry

end OMA.S_mo_145398_c2
