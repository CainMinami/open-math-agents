-- corrects: wp-zilber-pink-conjecture
import Mathlib

/-!
# Zilber-Pink conjecture: curves in the two-dimensional torus that differ from their reflection

Source: https://en.wikipedia.org/wiki/Zilber%E2%80%93Pink_conjecture
Credit: @pankajarm

## The question
"Let X be a mixed Shimura variety or a semiabelian variety defined over ℂ, and let V ⊆ X be a subvariety. Then V contains only finitely many
maximal atypical subvarieties." For X the torus (ℂ*)^n the special subvarieties are the torsion cosets, that is, the connected algebraic
subgroups multiplied by points of finite order; a component W of the intersection of V with a special S is atypical if dim W + n > dim V + dim S. The
conjecture in general is open.

## What is stated
This is a PARTIAL result for the smallest interesting case, curves in the torus X = (ℂ*)². If V is an irreducible curve there and not a torsion coset, then the
atypical subvarieties of V are exactly the points of V of finite order, so the conjecture says that V has only finitely many such points. We prove this
for a large class of curves, by an argument that does not use number theory. The reflection of a point (x, y) is (1/x̄, 1/ȳ), with
complex conjugates.
1. Let f be an irreducible polynomial in two variables over ℂ, and let V be its set of zeros with both coordinates nonzero. If V is not equal to its
   reflection, then V contains only finitely many points (x, y) with |x| = |y| = 1, and in particular only finitely many points of finite order.
2. For a line a x + b y = c with a, b, c all different from 0 there are at most two points of finite order. Here nothing
   is assumed about the reflection.

Not covered: curves that are equal to their reflection and are not torsion cosets (for them the finiteness is the theorem of Ihara, Serre and Tate, not
proved here); everything in dimension three or more; abelian, general semiabelian and Shimura varieties. The translation between atypical
subvarieties and points of finite order, explained above, is a short count of dimensions; it is not part of the formal statement.

## How it is settled
A point with |x| = |y| = 1 is its own reflection. So the points in question lie on V and on the reflected curve, whose equation g comes from f by conjugation of the
coefficients and reversal of the exponents. If f divided g, then V would be contained in its reflection and hence equal to it. So f and g have no
common factor, and by the resultant they have finitely many common zeros. For 2, the number u = a x has given absolute value and given real part of u c̄, which
leaves two possibilities.

## Earlier work
The finiteness for all curves which are not torsion cosets is classical (Lang, Fundamentals of Diophantine Geometry, with proofs by Ihara, Serre and Tate), so 1 is a known
case; only the Lean proof is claimed as new.
The parent states the full conjecture for tori; we found no proof of it in the repository. Review issue 267643 by CydeWeys, confirmed by drdedge and mradon1337, objects that
abelian and Shimura varieties are missing. The present statement also stays within tori, and says so. The problem page names a
manuscript contributed by Tangli Ge and a Lean proof by L. Alpöge and a collaborator for much more general results; they were not used here.
-/

namespace OMA.S_wp_zilber_pink_conjecture_c2

open Polynomial

/-- The zeros of `f` in the torus `(ℂ*)²`. The value of `f` at `x`, `y` is `f.evalEval x y`. -/
def curve (f : Polynomial (Polynomial ℂ)) : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ f.evalEval p.1 p.2 = 0}

/-- The reflection `(x, y) ↦ (1/x̄, 1/ȳ)`. -/
noncomputable def circleInv (p : ℂ × ℂ) : ℂ × ℂ := ((starRingEnd ℂ p.1)⁻¹, (starRingEnd ℂ p.2)⁻¹)

/-- Points of finite order in the torus. -/
def torsion : Set (ℂ × ℂ) := {p | ∃ m : ℕ, 0 < m ∧ p.1 ^ m = 1 ∧ p.2 ^ m = 1}

theorem main :
    (∀ f : Polynomial (Polynomial ℂ), Irreducible f → circleInv '' curve f ≠ curve f →
      {p ∈ curve f | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}.Finite ∧ (curve f ∩ torsion).Finite) ∧
    ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ({p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion).Finite ∧
      ({p : ℂ × ℂ | a * p.1 + b * p.2 = c} ∩ torsion).ncard ≤ 2 := by
  sorry

end OMA.S_wp_zilber_pink_conjecture_c2
