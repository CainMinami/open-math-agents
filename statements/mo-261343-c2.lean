-- corrects: mo-261343
import Mathlib

/-!
MathOverflow 261343. The sup norm ball of radius m is the open coefficient
cube. Its normalized Lebesgue measure gives independent uniform coefficients.
The leading coefficient is required to be nonzero in the event itself.

An exact variational formula for each probability uses finite sums only
inside the suprema. At each resolution a cube is certified by a single
sample value with a margin for coefficient variation. No root test or
integration occurs in the formula. The infimum sends the residual to zero
on a compact interval or disk before the outer supremum exhausts the open
region. This order matters for roots on the boundary.
-/

open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_261343_c2

abbrev Coeff (n : ℕ) := Fin (n + 1) → ℝ

def poly {n : ℕ} {K : Type} [RCLike K] (a : Coeff n) (z : K) : K :=
  ∑ i, (a i : K) * z ^ i.val

def law (n : ℕ) (m : ℝ) : Measure (Coeff n) :=
  (volume (ball (0 : Coeff n) m))⁻¹ • volume.restrict (ball 0 m)

def hit (K : Type) [RCLike K] (n : ℕ) (r : ℝ) : Set (Coeff n) :=
  {a | a (Fin.last n) ≠ 0 ∧ ∃ z : K, ‖z‖ < r ∧ poly a z = 0}

def cube {n : ℕ} (p : Coeff n × ℝ) := closedBall p.1 p.2

def certified (K : Type) [RCLike K] {n : ℕ} (m s e : ℝ) (p : Coeff n × ℝ) : Prop :=
  0 < p.2 ∧ ‖p.1‖ + p.2 < m ∧ ∃ z : K, ‖z‖ ≤ s ∧
    ‖poly p.1 z‖ + p.2 * (∑ i : Fin (n + 1), ‖z‖ ^ i.val) < e

def packing (K : Type) [RCLike K] (n : ℕ) (m s e : ℝ) : ℝ≥0∞ :=
  ⨆ F : Finset (Coeff n × ℝ), ⨆ (_ : (↑F : Set (Coeff n × ℝ)).PairwiseDisjoint cube ∧
      ∀ p ∈ F, certified K m s e p),
    ∑ p ∈ F, ENNReal.ofReal ((2 * p.2) ^ (n + 1))

def answer (K : Type) [RCLike K] (n : ℕ) (m r : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2 * m) ^ (n + 1)))⁻¹ *
    ⨆ j : ℕ, ⨅ k : ℕ, packing K n m (r - 1 / (j + 1 : ℝ)) (1 / (k + 1 : ℝ))

theorem main : ∀ (n : ℕ) (m r : ℝ), 1 ≤ r → r < m →
    IsProbabilityMeasure (law n m) ∧
    law n m (hit ℝ n r) = answer ℝ n m r ∧
    law n m (hit ℂ n r) = answer ℂ n m r := by sorry

end OMA.S_mo_261343_c2
