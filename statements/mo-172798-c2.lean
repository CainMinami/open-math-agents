-- corrects: mo-172798
import Mathlib

/-!
MathOverflow 172798. Exact lattice quadrature with precomputed adjugates.
The reciprocal of a zero denominator is infinite. At stage m both the radius
and the height cutoff are m+1. For each positive mesh denominator N the
lattice sum has finite support. The outer supremum includes divergence.
-/

namespace OMA.S_mo_172798_c2
open MeasureTheory Matrix Filter
open scoped ENNReal Pointwise Topology
noncomputable section

variable {d n : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def weight (a b : ℝ) (p : ℝ) (q : Fin n → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (p ^ a * ∏ i, q i ^ b))⁻¹

def quad (A : Mat d) (k : ℝ) (v : V d) : ℝ :=
  A.det + (k • v) ⬝ᵥ (Aᵀ.adjugate *ᵥ v)

def grid (d m N : ℕ) : Set (V d) :=
  Metric.closedBall 0 ((m : ℝ) + 1) ∩
    (N : ℝ)⁻¹ • Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

def sample (f : V d → ℝ≥0∞) (m N : ℕ) : ℝ :=
  (∑' x : grid d m N, (min (f x) ((m : ℝ≥0∞) + 1)).toReal) / (N : ℝ) ^ d

theorem main : ∀ {d n : ℕ} (A B : Mat d) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (y₀ : V d) (y : Fin n → V d),
    (∫⁻ x : V d, weight a b
      (A + k • vecMulVec (x - y₀) (x - y₀)).det
      (fun i => (B + vecMulVec (x - y i) (x - y i)).det)) =
    ⨆ m : ℕ, ENNReal.ofReal (limUnder atTop (sample (fun x =>
      weight a b (quad A k (x - y₀)) (fun i => quad B 1 (x - y i))) m)) := by sorry

end
end OMA.S_mo_172798_c2
