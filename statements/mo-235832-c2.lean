-- corrects: mo-235832
import Mathlib

/-!
https://mathoverflow.net/questions/235832/fubini-study-form-on-weighted-projective-spaces

Use the global action groupoid presentation [moment⁻¹(c) / S¹] of weighted
projective space. A form here is represented upstairs by a basic form.
The normalization is twice the usual moment and ambient ω = Im ⟪u,v⟫.
At a level representative z the complex tangent is V / ℂ N, N = diag(w) z.
On real level tangents the ambiguity is just ℝ iN. The simultaneous change
of representatives below includes the isotropy action at every point.
The pullback identity with the constant ambient form gives the closed form
on the level. The horizontal formula also evaluates it on arbitrary complex
tangent representatives, where multiplication by i represents J.
-/
namespace OMA.S_mo_235832_c2
noncomputable section
open scoped ComplexInnerProductSpace ContDiff
open Complex
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
variable {n : ℕ}

def moment (w : Fin (n+1) → ℕ) (z : V n) : ℝ := ∑ j, (w j : ℝ) * ‖z j‖ ^ 2

def normal (w : Fin (n+1) → ℕ) (z : V n) : V n :=
  WithLp.toLp 2 fun j => (w j : ℂ) * z j

def act (w : Fin (n+1) → ℕ) (t : ℂ) (z : V n) : V n :=
  WithLp.toLp 2 fun j => t ^ w j * z j

def horizontal (N u : V n) : V n := u - (⟪N,u⟫ / ⟪N,N⟫) • N

def fs (w : Fin (n+1) → ℕ) (z u v : V n) : ℝ :=
  ⟪horizontal (normal w z) u, horizontal (normal w z) v⟫.im

theorem main : ∀ (n : ℕ) (w : Fin (n+1) → ℕ), (∀ j, 0 < w j) →
    ∀ c : ℝ, 0 < c → ∀ z : V n, moment w z = c →
    let N := normal w z
    N ≠ 0 ∧
    (∀ u v : V n, ContDiffAt ℝ ∞ (fun p => fs w p u v) z) ∧
    (∀ u : V n, HasDerivAt (fun r : ℝ => moment w (z + r • u)) (2 * ⟪N,u⟫.re) 0) ∧
    (∀ u : V n, ⟪N,horizontal N u⟫ = 0 ∧
      (⟪N,u⟫.re = 0 → ∃ r : ℝ, u = horizontal N u + (r * I : ℂ) • N)) ∧
    (∀ t : ℂ, ‖t‖ = 1 → moment w (act w t z) = c ∧
      ∀ (u v : V n) (a b : ℂ),
        fs w (act w t z) (act w t u + a • normal w (act w t z))
          (act w t v + b • normal w (act w t z)) = fs w z u v) ∧
    (∀ u v : V n, ⟪N,u⟫.re = 0 → ⟪N,v⟫.re = 0 → fs w z u v = ⟪u,v⟫.im) ∧
    (∀ u v : V n, fs w z u v = -fs w z v u ∧ fs w z (I • u) (I • v) = fs w z u v) ∧
    (∀ (u v x : V n) (r : ℝ), fs w z u (v + r • x) = fs w z u v + r * fs w z u x) ∧
    (∀ u : V n, 0 < fs w z u (I • u) ↔ ¬ ∃ a : ℂ, u = a • N) := by sorry
end
end OMA.S_mo_235832_c2
