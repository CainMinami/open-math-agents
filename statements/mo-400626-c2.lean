-- corrects: mo-400626
import Mathlib

/-!
MathOverflow 400626. A universal reconstruction from ordinary base integrals
would work in particular on the zero-dimensional real vector space X (one
0-cell), with P = {±1} acting trivially. Every region is then fixed.
In a unit frame a lifted action is a unitary character on the sole fiber.
We use the equivariant line bundle classification in the question to represent
classes by isomorphism classes directly.

Write the unitary connection as d + iA. Its real curvature coefficient is
dA since U(1) is abelian. All potentials and gauge transformations on this
base are smooth and the lifts preserve every connection. We give the decoder
the full indexed tables of pullback integrals, including arbitrary parameter
subsets and parametrizations, so region selection may even be adaptive.
This concerns ordinary integrals only; equivariant holonomy with a fiber
identification supplied by the lift is additional information.
-/
namespace OMA.S_mo_400626_c2

noncomputable section

abbrev X := Fin 0 → ℝ
abbrev P := ℤˣ
abbrev Potential := X → X →L[ℝ] ℝ

structure Lift where
  act : P →* ℂˣ
  unitary : ∀ g, ‖(act g : ℂ)‖ = 1

def Iso (r s : Lift) : Prop :=
  ∃ f : ℂ ≃ₗ[ℂ] ℂ, ∀ g z, f ((r.act g : ℂ) * z) = (s.act g : ℂ) * f z

def curvature (A : Potential) (x u v : X) : ℝ :=
  fderiv ℝ A x u v - fderiv ℝ A x v u

structure Observations where
  lines : (ℝ → X) → Set ℝ → ℝ
  surfaces : (ℝ × ℝ → X) → Set (ℝ × ℝ) → ℝ

def observe (A : Potential) : Observations where
  lines γ D := ∫ t in D, A (γ t) (deriv γ t)
  surfaces σ D := ∫ p in D, curvature A (σ p)
    (fderiv ℝ σ p (1, 0)) (fderiv ℝ σ p (0, 1))

/-- No rule recovers the class even if each lift may choose its own potential.
A class is encoded by its set of representatives. -/
theorem main :
    ¬ ∃ recover : Observations → Set Lift, ∀ r : Lift,
      ∃ A : Potential, recover (observe A) = {s | Iso r s} := by sorry

end
end OMA.S_mo_400626_c2
