-- corrects: mo-85401
import Mathlib

/-!
# Open sets and Poincaré's inequality
https://mathoverflow.net/questions/85401

A relative capacity criterion of Maz'ya type. For every open set, including unbounded
sets, the Dirichlet Poincaré inequality holds if and only if some uniform positive
multiple of the volume of each compact subset is bounded by its relative 2-capacity.
We realize H₀¹ as the closed graph space obtained from zero-extended test functions
and their differentials. The dual Euclidean norm is the norm of the gradient.
-/

namespace OMA.S_mo_85401_c2

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Test {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

/-- A scalar field and a covector field, each in L² on the ambient space. -/
abbrev GraphSpace (d : ℕ) :=
  Lp ℝ 2 (volume : Measure (E d)) ×
  Lp (E d →L[ℝ] ℝ) 2 (volume : Measure (E d))

/-- The graph model of H₀¹(Ω). Both components of the test pairs vanish
outside Ω, so taking the closure here uses the same topology as on Ω. -/
noncomputable def H10 {d : ℕ} (Ω : Set (E d)) : Set (GraphSpace d) :=
  closure {z | ∃ u : E d → ℝ, Test Ω u ∧
    ∃ (hu : MemLp u 2 volume) (hD : MemLp (fderiv ℝ u) 2 volume),
      z = (hu.toLp u, hD.toLp (fderiv ℝ u))}

/-- Squared Poincaré inequality. The operator norm of the differential
is the Euclidean norm of the gradient. -/
def Poincare {d : ℕ} (Ω : Set (E d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ H10 Ω, ‖z.1‖ ^ 2 ≤ C * ‖z.2‖ ^ 2

/-- Relative Dirichlet capacity, taking the infimum over smooth majorants of 1 on K. -/
noncomputable def capacity {d : ℕ} (Ω K : Set (E d)) : ℝ≥0∞ :=
  ⨅ (u : E d → ℝ) (_ : Test Ω u) (_ : ∀ x ∈ K, 1 ≤ u x),
    ENNReal.ofReal (∫ x, ‖fderiv ℝ u x‖ ^ 2)

def CapacityBound {d : ℕ} (Ω : Set (E d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    ENNReal.ofReal (volume.real K / C) ≤ capacity Ω K

theorem main : ∀ (d : ℕ) (Ω : Set (E d)), IsOpen Ω →
    (Poincare Ω ↔ CapacityBound Ω) := by sorry

end OMA.S_mo_85401_c2
