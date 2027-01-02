-- corrects: mo-441390
import Mathlib

/-!
# Squared traces determine a faithful projective representation
https://mathoverflow.net/questions/441390

We give a group-theoretic generalization. Closed orientable surface groups
of genus at least two are torsion-free and have nonabelian derived group.
Indeed the standard presentation surjects onto the free group on two letters
by killing the b-generators and all but two a-generators. The commutator of
the two free generators and its conjugate by the first generator do not
commute. Discreteness of the faithful representations is unnecessary.

PSL₂(ℝ) is SL₂(ℝ) modulo ±I. Choose the representative with nonnegative
trace in each class, choosing I at the identity. The multiplication law
is only imposed up to sign, so no homomorphic lift is assumed. Trace zero
would give a projective involution and is ruled out in the proof. Thus
conjugacy of these normalized representatives by one invertible real matrix
is precisely conjugacy by its class in PGL₂(ℝ), of either determinant sign.
-/
namespace OMA.S_mo_441390_c2

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

structure FaithfulPSL {Γ : Type} [Group Γ] (A : Γ → Mat) : Prop where
  identity : A 1 = 1
  special : ∀ x, (A x).det = 1
  normalized : ∀ x, 0 ≤ (A x).trace
  product : ∀ x y, A x * A y = A (x * y) ∨ A x * A y = -A (x * y)
  faithful : ∀ x y, A x = A y ∨ A x = -A y → x = y

def commWord {Γ : Type} [Group Γ] (x y : Γ) : Γ := x * y * (y * x)⁻¹

theorem main : ∀ (Γ : Type) [Group Γ],
    (∀ x : Γ, x * x = 1 → x = 1) →
    (∃ a b c d : Γ, commWord a b * commWord c d ≠ commWord c d * commWord a b) →
    ∀ A B : Γ → Mat, FaithfulPSL A → FaithfulPSL B →
    (∀ x, (A x).trace ^ 2 = (B x).trace ^ 2) →
    ∃ P : Mat, P.det ≠ 0 ∧ ∀ x, P * A x = B x * P := by sorry

end OMA.S_mo_441390_c2
