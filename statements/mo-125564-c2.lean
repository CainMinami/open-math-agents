-- corrects: mo-125564
import Mathlib

/-!
MathOverflow 125564, variant of Haar measure.

For size n+1 use relative angles x, a, b, t. The two lists are
μᵢ = x + π/2 + Aᵢ and νⱼ = x - Bⱼ where A = (t,a), B = (0,b).
This affine change has absolute Jacobian one. Thus cos (μᵢ - νⱼ)
is -sin (Aᵢ + Bⱼ). We separate the (0,0) factor and take absolute
values, so even the unsigned interpretation of the proposed density
is covered. The box is a full period in each coordinate.

On a compact homogeneous space the invariant probability is the image
of normalized Haar under the coset projection. We allow arbitrary
measurable angle readings of the cosets and any positive normalization.
-/
noncomputable section
namespace OMA.S_mo_125564_c2
open MeasureTheory Set
open scoped Real

abbrev Base (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)
abbrev G (n : ℕ) := Matrix.unitaryGroup (Fin (n+1)) ℂ × Matrix.unitaryGroup (Fin (n+1)) ℂ

variable {n : ℕ}

def box (n : ℕ) : Set (Base n) :=
  Ioo (-π) π ×ˢ (Set.pi univ (fun _ => Ioo (-π) π) ×ˢ Set.pi univ (fun _ => Ioo (-π) π))

def angles (t : ℝ) (a : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons t a

def vand (u : Fin (n+1) → ℝ) : ℝ :=
  ∏ p ∈ (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun p => p.1 < p.2),
    2 * Real.sin (u p.2 - u p.1)

def rest (u v : Fin (n+1) → ℝ) : ℝ :=
  2 * ∏ p ∈ (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).erase (0,0),
    2 * Real.sin (u p.1 + v p.2)

def weight (z : Base n) (t : ℝ) : ℝ :=
  let u := angles t z.2.1
  let v := angles 0 z.2.2
  |vand u * vand v / rest u v|

def density (c : ℝ) (p : Base n × ℝ) : ℝ :=
  c * weight p.1 p.2 / |Real.sin p.2|

local instance groupBorel (n : ℕ) : MeasurableSpace (G n) := borel _

theorem main : ∀ (n : ℕ) (H : Subgroup (G n)) (_ : IsClosed (H : Set (G n)))
    (m : Measure (G n)) [Measure.IsHaarMeasure m] [IsProbabilityMeasure m]
    (read : (G n ⧸ H) → Base n × ℝ)
    (_ : Measurable (fun g : G n => read (QuotientGroup.mk g)))
    (c : ℝ), 0 < c →
    m.map (fun g : G n => read (QuotientGroup.mk g)) ≠
      ((volume.restrict (box n)).prod (volume.restrict (Ioo (-π) π))).withDensity
        (fun p => ENNReal.ofReal (density c p)) := by sorry

end OMA.S_mo_125564_c2
