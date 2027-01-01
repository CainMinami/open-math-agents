-- corrects: mo-361580
import Mathlib

namespace OMA.S_mo_361580_c2

/-- The standard left 1-cocycle condition for an action by automorphisms.
The coefficient group need not be commutative. -/
def IsNonabelianOneCocycle {G A : Type} [Group G] [Group A]
    (ρ : G →* MulAut A) (c : G → A) : Prop :=
  ∀ g k, c (g * k) = c g * ρ g (c k)

/-- The induced left action on functions by inverse translation. -/
def onFunctions (G X H : Type) [Group G] [MulAction G X] [Group H] :
    G →* MulAut (X → H) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' := by intro g k; ext f x; simp [mul_smul]

/-- The name is an H-valued cocycle for the action of G on X.
As suggested by YCor and LSpice on MathOverflow 361580, this is a
1-cocycle with coefficients in the function group X → H. To use the
left action convention, index each value by the endpoint y = g • x. -/
theorem main :
    ∀ (G X H : Type) [Group G] [MulAction G X] [Group H] (φ : G → X → H),
      (∀ g k x, φ (g * k) x = φ g (k • x) * φ k x) ↔
        IsNonabelianOneCocycle (onFunctions G X H) (fun g y => φ g (g⁻¹ • y)) := by
  sorry

end OMA.S_mo_361580_c2
