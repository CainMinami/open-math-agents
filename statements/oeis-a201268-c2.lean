-- corrects: oeis-a201268
import Mathlib

/-!
OEIS A201268, final conjecture of Artur Jasinski. Count distinct integral
abscissas, identifying the two signs of y. As in the d = -297 example,
the ordering concerns all points on the curve, regardless of extension.
A200656 defines extremality by rounding sqrt(x³) to the nearest integer.
For nonzero d the rounded ordinate must be positive, so the half-unit
interval can be squared. Its endpoints cannot give an integral cube.

We assert the final-segment property unconditionally. When there are k
extremal abscissas, they are exactly the points of descending rank 1 to k.
The rank test counts distinct strictly larger abscissas via finite subsets.
-/
namespace OMA.S_oeis_a201268_c2

def onCurve (d x : ℤ) : Prop :=
  ∃ y : ℕ, x ^ 3 - (y : ℤ) ^ 2 = d

def extremal (d x : ℤ) : Prop :=
  ∃ y : ℕ, x ^ 3 - (y : ℤ) ^ 2 = d ∧ 0 < y ∧
    (2 * (y : ℤ) - 1) ^ 2 ≤ 4 * x ^ 3 ∧ 4 * x ^ 3 < (2 * (y : ℤ) + 1) ^ 2

def topK (d x : ℤ) (k : ℕ) : Prop :=
  onCurve d x ∧ ∀ s : Finset ℤ, (∀ z ∈ s, onCurve d z ∧ x < z) → s.card < k

theorem main : ∀ d : ℤ, d ≠ 0 →
    (∀ x z : ℤ, extremal d x → onCurve d z → x < z → extremal d z) ∧
    (∀ e : Finset ℤ, (∀ x, x ∈ e ↔ extremal d x) →
      ∀ x, extremal d x ↔ topK d x e.card) := by sorry

end OMA.S_oeis_a201268_c2
