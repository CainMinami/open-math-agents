-- corrects: mo-320639
import Mathlib

/-!
For the optimization problem at https://mathoverflow.net/questions/320639,
even an unrestricted solver must return a finite maximum on every
admissible input. We ask for such a solver without any runtime bound,
since impossibility already at this level rules out efficient algorithms.
Smoothness means nonsingularity at every real point of the curve.
-/
namespace OMA.S_mo_320639_c2

open MvPolynomial

def SmoothCurve (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ z : Fin 2 → ℝ, eval z p = 0 → ∃ i, eval z (pderiv i p) ≠ 0

def OnCurve (p : MvPolynomial (Fin 2) ℝ) (s t : Finset ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, eval ![x, y] p = 0

theorem main : ∃ solve : MvPolynomial (Fin 2) ℝ → Finset ℝ × Finset ℝ,
    ∀ p, Irreducible p → SmoothCurve p →
      OnCurve p (solve p).1 (solve p).2 ∧
      ∀ s t, OnCurve p s t →
        s.card * t.card ≤ (solve p).1.card * (solve p).2.card := by sorry

end OMA.S_mo_320639_c2
