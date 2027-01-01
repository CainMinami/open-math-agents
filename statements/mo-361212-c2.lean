-- corrects: mo-361212
import Mathlib

/-!
MathOverflow 361212. A counterexample to the conjugate-point assertion alone
answers the combined question negatively. We test it on smooth metrics
g = -dt² + f(t)² dx² + dy² on all of ℝ³. Positivity of f gives signature
(-,+,+). At every point the coordinate x,y plane is spacelike.

The nonzero Christoffel symbols (up to symmetry) are Γᵗₓₓ = f f'
and Γˣₜₓ = f'/f. Thus R(∂t,∂x)∂x = f f'' ∂t, and all components
involving ∂y vanish. By curvature symmetries the numerator g(R(u,v)v,u)
is -f f'' times the squared t,x minor. The positive leading minor and
positive Gram determinant test precisely for a basis of a spacelike plane.
All curvature tests are independent of the base coordinates x and y.
-/

namespace OMA.S_mo_361212_c2

abbrev V := ℝ × ℝ × ℝ

def metric (f : ℝ → ℝ) (t : ℝ) (u v : V) : ℝ :=
  -(u.1 * v.1) + f t ^ 2 * u.2.1 * v.2.1 + u.2.2 * v.2.2

def gramDet (f : ℝ → ℝ) (t : ℝ) (u v : V) : ℝ :=
  metric f t u u * metric f t v v - metric f t u v ^ 2

def SpacelikeFrame (f : ℝ → ℝ) (t : ℝ) (u v : V) : Prop :=
  0 < metric f t u u ∧ 0 < gramDet f t u v

noncomputable def sectional (f : ℝ → ℝ) (t : ℝ) (u v : V) : ℝ :=
  -(f t * deriv (deriv f) t * (u.1 * v.2.1 - u.2.1 * v.1)^2) / gramDet f t u v

def NonpositiveSpacelike (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, (∃ u v : V, SpacelikeFrame f t u v) ∧
    ∀ u v : V, SpacelikeFrame f t u v → sectional f t u v ≤ 0

def SpacelikeGeodesic (f t x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 t ∧ ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧ ∀ s : ℝ,
    0 < metric f (t s) (deriv t s, deriv x s, deriv y s)
      (deriv t s, deriv x s, deriv y s) ∧
    deriv (deriv t) s + f (t s) * deriv f (t s) * (deriv x s)^2 = 0 ∧
    deriv (deriv x) s + 2 * (deriv f (t s) / f (t s)) * deriv t s * deriv x s = 0 ∧
    deriv (deriv y) s = 0

/-- Linearization of all three affine geodesic equations in direction (A,B,C). -/
def Jacobi (f t x _y A B C : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧ ContDiff ℝ 2 C ∧ ∀ s : ℝ,
    deriv (deriv A) s +
      ((deriv f (t s))^2 + f (t s) * deriv (deriv f) (t s)) * A s * (deriv x s)^2 +
      2 * f (t s) * deriv f (t s) * deriv x s * deriv B s = 0 ∧
    deriv (deriv B) s +
      2 * ((deriv (deriv f) (t s) * f (t s) - (deriv f (t s))^2) / (f (t s))^2) *
        A s * deriv t s * deriv x s +
      2 * (deriv f (t s) / f (t s)) * (deriv A s * deriv x s + deriv t s * deriv B s) = 0 ∧
    deriv (deriv C) s = 0

theorem main :
    ∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → (∀ t, 0 < f t) →
    SimplyConnectedSpace V → NonpositiveSpacelike f →
    ∀ t x y : ℝ → ℝ, SpacelikeGeodesic f t x y →
    ∀ a b : ℝ, a < b → ¬ ∃ A B C : ℝ → ℝ, Jacobi f t x y A B C ∧
      (A a, B a, C a) = 0 ∧ (A b, B b, C b) = 0 ∧
      ∃ s ∈ Set.Ioo a b, (A s, B s, C s) ≠ 0 := by sorry

end OMA.S_mo_361212_c2
