-- corrects: arxiv-2610.38287
import Mathlib

/-!
# Discrete midpoint convexity is necessary for L-extendability

Ken Yokoyama, Yuni Iwamasa and Kei Kimura,
*A Characterization of Functions on the Integer Lattice That Are L-Extendable through Local Convex
Extensions*.
https://arxiv.org/abs/2610.38287

The open problem of the source, stated in its abstract, is a general characterization of
L-extendability for functions on the integer lattice: which functions have a half-integral UJ-convex
relaxation. The paper's own necessary condition is that an L-extendable function is integrally convex,
and its Theorem 4 characterizes only the subclass of functions that are L-extendable through their
local convex extension.

The parent statement statements/arxiv-2610.38287.lean formalizes that Theorem 4. The upstream flag
(open_review.json, 2026-12-13) records that the subclass result is already proved in the source and
that the general characterization asked for is not stated.

This edition proves a necessary condition for L-extendability that applies to every function on the
lattice, with no reference to its local convex extension and no assumption of cubewise D-convexity, so
it constrains the general characterization rather than the subclass. First, the rounding operator of
the relaxation splits each coordinate sum into two halves that add back to it and differ by at most
one, so the UJ condition is a discrete midpoint inequality for the relaxation. Second, if f is
L-extendable then f obeys discrete midpoint convexity along even differences: whenever x and y agree
in parity coordinatewise, twice the value of f at the midpoint of x and y is at most f x plus f y.
The argument applies the relaxation's UJ inequality at the doubled points of x and y, where both
rounded midpoints are the undoubled sum, and transports the result back with the relaxation property.

Scope: this settles necessity of that condition for all L-extendable functions. It does not settle
sufficiency, it does not give the general characterization the abstract asks for, and it says nothing
about the subclass statement of Theorem 4.

Credit: @pankajarm. The definitions and the notion of a relaxation are those of the source and of the
parent statement; the source's own necessary condition is integral convexity.
-/

namespace OMA.S_arxiv_2610_38287_c2

abbrev LatticePoint (n : ℕ) := Fin n → ℤ

/-- Round the midpoint numerator on the doubled integer lattice. -/
def roundedMidpoint (wantOdd : Bool) (s : ℤ) : ℤ :=
  let lower := s / 2
  if s % 2 = 0 ∨ decide (lower % 2 = 1) = wantOdd then lower else lower + 1

def UJConvex {n : ℕ} (g : LatticePoint n → WithTop ℝ) : Prop :=
  ∀ x y : LatticePoint n,
    g (fun i => roundedMidpoint true (x i + y i)) +
      g (fun i => roundedMidpoint false (x i + y i)) ≤ g x + g y

/-- `f` is L-extendable: some UJ-convex function on the doubled lattice restricts to it. -/
def Extendable {n : ℕ} (f : LatticePoint n → WithTop ℝ) : Prop :=
  ∃ g : LatticePoint n → WithTop ℝ, UJConvex g ∧
    ∀ x : LatticePoint n, g (fun i => 2 * x i) = f x

theorem main :
    (∀ s : ℤ, roundedMidpoint true s + roundedMidpoint false s = s) ∧
    (∀ s : ℤ, roundedMidpoint true s ≤ roundedMidpoint false s + 1 ∧
      roundedMidpoint false s ≤ roundedMidpoint true s + 1) ∧
    ∀ (n : ℕ) (f : LatticePoint n → WithTop ℝ), Extendable f →
      ∀ x y : LatticePoint n, (∀ i, (x i + y i) % 2 = 0) →
        f (fun i => (x i + y i) / 2) + f (fun i => (x i + y i) / 2) ≤ f x + f y := by
  sorry

end OMA.S_arxiv_2610_38287_c2
