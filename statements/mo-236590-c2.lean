-- corrects: mo-236590
import Mathlib

/-!
MathOverflow 236590, Equations for Elliptic Curves
https://mathoverflow.net/questions/236590

We use the one-point function-ring description of a pointed curve over K.
A is the ring of functions regular off the rational point P, embedded in
the geometric function field F over an algebraic closure L. Normality
after adjoining L expresses smoothness on the affine open. On A the
function d is minus the order at P, with d(0) set to zero. Cancellation
of leading terms over K records that the residue field at P is K.
The genus is measured by the number of gaps at P (Weierstrass gap theorem).

An odd model describes the entire affine ring, hence also its fraction
field. The unique normal forms make the cover free of degree two over
K[x]. The pole divisor of x is 2P, so infinity is a rational branch
point. No map, branch point of a given map, or equation is supplied.
In genus two the criterion concerns the specified P.
-/

namespace OMA.S_mo_236590_c2

open Polynomial

structure PoleOrder {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) (d : F → ℕ) : Prop where
  const : ∀ c : K, d (algebraMap K F c) = 0
  regular : ∀ {u : F}, u ∈ A → d u = 0 → ∃ c : K, u = algebraMap K F c
  mul : ∀ {u v : F}, u ∈ A → v ∈ A → u ≠ 0 → v ≠ 0 → d (u * v) = d u + d v
  add : ∀ {u v : F}, u ∈ A → v ∈ A → d u ≠ d v → d (u + v) = max (d u) (d v)
  cancel : ∀ {u v : F}, u ∈ A → v ∈ A → 0 < d u → d u = d v →
    ∃ c : K, d (u - algebraMap K F c * v) < d u

def gaps {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) (d : F → ℕ) : Set ℕ :=
  {n | ¬ ∃ u ∈ A, d u = n}

def OddModel {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : Subalgebra K F) (d : F → ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ f : K[X],
    d x = 2 ∧ d y = m ∧ Transcendental K x ∧
    f.natDegree = m ∧ f.Separable ∧ y ^ 2 = aeval x f ∧
    ∀ u ∈ A, ∃! b : K[X] × K[X], u = aeval x b.1 + aeval x b.2 * y

theorem main : ∀ (K L F : Type) [Field K] [Field L] [Field F]
    [Algebra K L] [IsAlgClosure K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    (A : Subalgebra K F) (d : F → ℕ), (2 : K) ≠ 0 →
    IsIntegrallyClosedIn (Algebra.adjoin L (A : Set F)) F → PoleOrder A d →
    ((gaps A d).encard = 1 → OddModel A d 3) ∧
    ((gaps A d).encard = 2 → (OddModel A d 5 ↔ 2 ∉ gaps A d)) := by sorry

end OMA.S_mo_236590_c2
