-- corrects: mo-314075
import Mathlib

/-! # Conserved positive charge for a PDE

MathOverflow 314075 asks whether a nonconstant nonnegative local density
can obey the continuity equation and be independent of the positive
frequency on the specified family of plane waves. We state the negative
answer for arbitrary positive mass and Planck constant. Smoothness means
C∞, and the two functions may use jets of any common finite order.
-/

namespace OMA.S_mo_314075_c2
open scoped ContDiff
noncomputable section

abbrev Jet (k : ℕ) := (Fin (k+1) → ℝ) × (Fin (k+1) → ℝ)

def jet (k : ℕ) (U : ℝ → ℝ → ℝ) (x t : ℝ) : Jet k :=
  (fun i => iteratedDeriv i.val (fun y => U y t) x,
   fun i => iteratedDeriv i.val (fun y => deriv (U y) t) x)

def Solution (m hbar : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry U) ∧
    ∀ x t, deriv (deriv (U x)) t =
      -(hbar^2 / (4*m^2)) * iteratedDeriv 4 (fun y => U y t) x

def Conserved (m hbar : ℝ) {k : ℕ} (p j : Jet k → ℝ) : Prop :=
  ∀ U, Solution m hbar U → ∀ x t,
    deriv (fun τ => p (jet k U x τ)) t + deriv (fun y => j (jet k U y t)) x = 0

def wave (m hbar w : ℝ) (x t : ℝ) : ℝ :=
  Real.cos (Real.sqrt (2*m*w/hbar) * x - w*t)

theorem main : ∀ m hbar : ℝ, 0 < m → 0 < hbar →
    ¬ ∃ (k : ℕ) (p j : Jet k → ℝ), ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ j ∧
      (∀ z, 0 ≤ p z) ∧ (∃ z w, p z ≠ p w) ∧
      Conserved m hbar p j ∧
      ∀ x t w v : ℝ, 0 < w → 0 < v →
        p (jet k (wave m hbar w) x t) = p (jet k (wave m hbar v) x t) := by sorry

end
end OMA.S_mo_314075_c2
