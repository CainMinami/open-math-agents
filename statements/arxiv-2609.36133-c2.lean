-- corrects: arxiv-2609.36133
import Mathlib

/-!
# Among plane sets of unit area, the disc has the largest slicing cost

Source: https://arxiv.org/abs/2609.36133 (version 1), Conjecture 5.1: "Among all bounded open sets G
⊂ ℝ² with unit area, the disc has the maximum slicing cost. More precisely, ... we conjecture that
V(G) ≤ V(D) = (2 / (3 √π)) (1 + log 4), (5.1) where equality is achieved if and only if G is a
disc."

**What was wrong.** The equality case was read literally, "G is a disc" as a set. Then it is false
for a reason that has nothing to do with the question: the disc without its centre is open, has unit
area, is not a disc, and has the same slicing cost, since a point has length zero.

**What changed.** In the equality case, G is a disc up to a set of area zero. Only this direction is
stated, because the other one is the definition of V(D) when G is a disc. The function that is
integrated in the cost must be measurable. Second reading: G must have finite perimeter, as in
Definition 1.3 and in (OSP) of the source; without it the statement covered more sets than the
conjecture.

Notes.
* The plane is ℂ with its usual area. D is the open disc of area 1, of radius 1/√π.
* Finite perimeter is De Giorgi's: the integral over G of div φ is bounded over the C¹ vector fields
  φ with compact support and |φ| ≤ 1. The disc has finite perimeter.
* A slicing of G (Definition 1.3) is an increasing family of subsets Ω(t) of G, for t in [0, 1],
  with Ω(t) of area t. Its cost is the integral over t of the length (one-dimensional Hausdorff
  measure) of G ∩ ∂Ω(t), and V(G) is the infimum of the costs.
* The value of V(D) is computed in the appendix of the source. A numerical integration, with
  circular arcs orthogonal to the circle, gives 0.89754 as well.
* Source, Section 5: the isoperimetric conjecture for convex sets (Conjecture 5.2) is related to
  this one, and the source proves (5.1) for several classes of sets.
-/

namespace OMA.S_arxiv_2609_36133_c2

open Set MeasureTheory
open scoped ENNReal

/-- The open disc of area 1 centred at 0. -/
noncomputable def unitDisc : Set ℂ :=
  Metric.ball 0 (Real.sqrt (1 / Real.pi))

/-- The length of the part of the boundary of A that lies in G. -/
noncomputable def relLength (G A : Set ℂ) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (G ∩ frontier A)

/-- Ω is a slicing of G (of area 1): the sets Ω(t), 0 ≤ t ≤ 1, lie in G, increase with t, and have
area t. The length of their relative boundary is a measurable function of t. -/
def Slicing (G : Set ℂ) (Ω : ℝ → Set ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, Ω t ⊆ G ∧ MeasurableSet (Ω t) ∧ volume (Ω t) = ENNReal.ofReal t) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → Ω s ⊆ Ω t) ∧
  AEMeasurable (fun t => relLength G (Ω t)) (volume.restrict (Icc (0 : ℝ) 1))

/-- G has finite perimeter (De Giorgi): ∫_G div φ is bounded above over the C¹ vector fields φ with
compact support and |φ| ≤ 1. -/
def HasFinitePerimeter (G : Set ℂ) : Prop :=
  ∃ C : ℝ, ∀ φ : ℂ → ℂ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
    ∫ x in G, ((fderiv ℝ φ x 1).re + (fderiv ℝ φ x Complex.I).im) ≤ C

/-- The slicing cost V(G): the infimum of the integral of the relative length of ∂Ω(t). -/
noncomputable def slicingValue (G : Set ℂ) : ℝ≥0∞ :=
  sInf {c | ∃ Ω, Slicing G Ω ∧ c = ∫⁻ t in Icc (0 : ℝ) 1, relLength G (Ω t)}

/-- **Conjecture 5.1 (slicing conjecture).** V(D) = 2 (1 + log 4) / (3 √π), every bounded open set
G of area 1 with finite perimeter has V(G) ≤ V(D), and if V(G) = V(D) then G is a disc up to a set
of area 0. -/
theorem main :
    slicingValue unitDisc = ENNReal.ofReal (2 / (3 * Real.sqrt Real.pi) * (1 + Real.log 4)) ∧
    ∀ G : Set ℂ, IsOpen G → Bornology.IsBounded G → HasFinitePerimeter G → volume G = 1 →
      slicingValue G ≤ slicingValue unitDisc ∧
      (slicingValue G = slicingValue unitDisc →
        ∃ (c : ℂ) (r : ℝ), volume (symmDiff G (Metric.ball c r)) = 0) := by
  sorry

end OMA.S_arxiv_2609_36133_c2
