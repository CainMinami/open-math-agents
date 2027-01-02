-- corrects: mo-180899
import Mathlib

/-!
# Two free boundaries for a spatially dependent obstacle
https://mathoverflow.net/questions/180899

We characterize all smooth-fit solutions of the proposed interval form with
L(l) < o < R(l). Spatial concavity of the differentiable obstacle is written
in supporting-tangent form. The trace c is determined by either tangent.
The two scalar equations below determine admissible boundaries independently
of u. No boundary or initial data selecting a unique pair were specified.

For each positive l, half the distributional second derivative of
w(x) = u(x,l) + c'(l) |x-o| is exactly the operator including the Dirac mass.
Global concavity gives its sign and affinity gives equality in the interval.
Smooth fit is stated from inside since the exterior equals the obstacle.
-/

namespace OMA.S_mo_180899_c2
open Set

noncomputable def tangent (g : ℝ → ℝ) (a x : ℝ) : ℝ :=
  g a + deriv g a * (x - a)

def Solves (o : ℝ) (G : ℝ → ℝ → ℝ) (L R c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ l : ℝ, 0 < l →
    let g := G l
    let v := fun x => u x l
    let w := fun x => v x + deriv c l * |x - o|
    v o = c l ∧ DifferentiableAt ℝ c l ∧
    (∀ x, g x ≤ v x) ∧ ConcaveOn ℝ univ w ∧
    (∃ m : ℝ, ∀ x ∈ Icc (L l) (R l), w x = c l + m * (x - o)) ∧
    (∀ x, x ≤ L l ∨ R l ≤ x → v x = g x) ∧
    HasDerivWithinAt v (deriv g (L l)) (Icc (L l) o) (L l) ∧
    HasDerivWithinAt v (deriv g (R l)) (Icc o (R l)) (R l)

noncomputable def reconstruct (o : ℝ) (G : ℝ → ℝ → ℝ) (L R : ℝ → ℝ)
    (x l : ℝ) : ℝ :=
  if x < L l ∨ R l < x then G l x
  else if x ≤ o then tangent (G l) (L l) x else tangent (G l) (R l) x

theorem main :
    ∀ (o : ℝ) (F : ℝ → ℝ → ℝ) (lam : ℝ → ℝ),
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => F p.1 p.2) →
      ContDiff ℝ ⊤ lam →
      (∀ x, ConvexOn ℝ (Ioi 0) (F x)) →
      let G := fun l x => F x l - lam x
      (∀ l, 0 < l → ∀ a x, G l x ≤ tangent (G l) a x) →
      ∀ (L R c : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        (∀ l, 0 < l → L l < o ∧ o < R l) →
        (Solves o G L R c u ↔
          (∀ l, 0 < l →
            tangent (G l) (L l) o = c l ∧ tangent (G l) (R l) o = c l ∧
            HasDerivAt c ((deriv (G l) (L l) - deriv (G l) (R l)) / 2) l) ∧
          (∀ x l, 0 < l → u x l = reconstruct o G L R x l)) := by sorry

end OMA.S_mo_180899_c2
