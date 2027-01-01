-- corrects: mo-260502
import Mathlib

/-!
MathOverflow 260502. A single increasing sequence of symmetric cutoffs must
work almost everywhere. The test uses only the Fourier coefficients and
the proposed majorant. A nonzero denominator has finitely many roots,
and the quotient is locally bounded away from them.
-/

namespace OMA.S_mo_260502_c2

open MeasureTheory Filter Set
open scoped Topology

noncomputable def partialSum (c : ℤ → ℂ) (n : ℕ) : C(UnitAddCircle, ℂ) :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k • fourier k

def passes (c : ℤ → ℂ) (b : ℝ → ℝ) : Prop :=
  ∃ N : ℕ → ℕ, StrictMono N ∧
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ∃ y : ℝ, y ≤ b x ∧
      Tendsto (fun j => ‖partialSum c (N j) (x : UnitAddCircle)‖) atTop (𝓝 y)

theorem main : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) →
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f x) →
    ((∃ p q : Polynomial ℝ, q ≠ 0 ∧
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ p.eval x / q.eval x) ↔
    (∃ p q : Polynomial ℝ, q ≠ 0 ∧
      passes (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun x => (f x : ℂ)))
        (fun x => p.eval x / q.eval x))) := by sorry

end OMA.S_mo_260502_c2
