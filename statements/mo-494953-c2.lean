-- corrects: mo-494953
import Mathlib

/-!
Two-point Jacobi fields on the real Grassmannian, MathOverflow 494953.

Use the orthogonal projector model of Gr(k,k+q) with its canonical metric.
An arbitrary initial adapted orthonormal frame Q and horizontal velocity A
give the geodesic Q(t) diag(I,0) Q(t)ᵀ. The first k columns span the plane.
In this horizontal frame the off-diagonal symmetric lift identifies rectangular
matrices with tangent vectors, and covariant differentiation differentiates
their entries. The curvature R(X,A)A is the lower left block of the double
commutator [[lift X,lift A],lift A]. See Bendokat, Zimmermann and Absil,
A Grassmann manifold handbook, for these coordinate conventions.

Use phase coordinates (J, DₜJ). Both endpoint data are in their respective
parallel frames. The upper right block of the phase exponential at one is
the differential of the Grassmann exponential in these coordinates.
-/
namespace OMA.S_mo_494953_c2
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise

abbrev Rect (k q : ℕ) := Matrix (Fin q) (Fin k) ℝ
abbrev Ambient (k q : ℕ) := Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin q) ℝ
abbrev Phase (k q : ℕ) := Rect k q × Rect k q
variable {k q : ℕ}

def frame (Q : Ambient k q) (A : Rect k q) (t : ℝ) : Ambient k q :=
  Q * exp (t • (fromBlocks 0 (-Aᵀ) A 0 : Ambient k q))

def geodesic (Q : Ambient k q) (A : Rect k q) (t : ℝ) : Ambient k q :=
  frame Q A t * fromBlocks 1 0 0 0 * (frame Q A t)ᵀ

def field (Q : Ambient k q) (A : Rect k q) (t : ℝ) (X : Rect k q) : Ambient k q :=
  frame Q A t * fromBlocks 0 Xᵀ X 0 * (frame Q A t)ᵀ

def curvature (A X : Rect k q) : Rect k q :=
  X * Aᵀ * A + A * Aᵀ * X - (A * Xᵀ * A + A * Xᵀ * A)

/-- The Grassmann Jacobi equation in parallel coordinates. -/
def Jacobi (A : Rect k q) (Z : ℝ → Phase k q) : Prop :=
  ∀ t, HasDerivAt Z ((Z t).2, -curvature A (Z t).1) t

def generator (A : Rect k q) : Phase k q →L[ℝ] Phase k q :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.2, -curvature A z.1)
    map_add' := by
      intro x y
      simp [curvature, Matrix.add_mul, Matrix.mul_add]
      abel
    map_smul' := by
      intro c x
      simp [curvature, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub] }

def opExp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    E →L[ℝ] E := exp T

def flow (A : Rect k q) (t : ℝ) : Phase k q →L[ℝ] Phase k q :=
  opExp (t • generator A)

def endpoint (A : Rect k q) : Rect k q →L[ℝ] Rect k q :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((flow A 1).comp (ContinuousLinearMap.inr ℝ _ _))

theorem main : ∀ (k q : ℕ), [NeZero k] → [NeZero q] →
    ∀ (Q : Ambient k q) (A : Rect k q), Qᵀ * Q = 1 →
    (∀ Z, Jacobi A Z → (Z 0).1 = 0 → (Z 1).1 = 0 → Z = 0) →
    ∀ u v : Rect k q,
    let w := (endpoint A).inverse (v - (flow A 1 (u, 0)).1)
    let Z := fun t => flow A t (u, w)
    (endpoint A).IsInvertible ∧ Jacobi A Z ∧ Z 0 = (u, w) ∧ (Z 1).1 = v ∧
    (∀ t, let P := geodesic Q A t
          let J := field Q A t (Z t).1
          Pᵀ = P ∧ P * P = P ∧ Jᵀ = J ∧ P * J + J * P = J) ∧
    ∀ Y, Jacobi A Y → (Y 0).1 = u → (Y 1).1 = v → Y = Z := by sorry

end
end OMA.S_mo_494953_c2
