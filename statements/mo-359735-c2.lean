-- corrects: mo-359735
import Mathlib

/-!
Manfred Weis, MathOverflow 359735 (CC BY-SA). Each pair of vertices is
used once as foci, with the remaining vertex on the boundary.
We give a convergent algebraic formula. Each term uses only arithmetic,
a square root, absolute values and finite polynomial coefficient operations.
There are no quadratures, intersection points or spatial samples in the formula.
-/
namespace OMA.S_mo_359735_c2
open MeasureTheory Filter Topology MvPolynomial
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Poly := MvPolynomial Bool ℝ

def apex (a b c : ℝ) : Pt :=
  let x := (b^2 + c^2 - a^2) / (2*c)
  (x, Real.sqrt (b^2 - x^2))

def radiusTo (u p : Pt) := Real.sqrt ((p.1-u.1)^2 + (p.2-u.2)^2)

def ellipse (u v : Pt) (l : ℝ) : Set Pt :=
  {p | radiusTo u p + radiusTo v p ≤ l}

def region (a b c : ℝ) : Set Pt :=
  ellipse (0,0) (c,0) (a+b) ∩ ellipse (c,0) (apex a b c) (b+c) ∩
    ellipse (apex a b c) (0,0) (c+a)

/-- Coefficient bound on the square of radius r, with one unit of slack. -/
def scaleP (r : ℝ) (q : Poly) : ℝ :=
  1 + ∑ d ∈ q.support, |coeff d q| * (r ^ d true * r ^ d false)

/-- Polynomial iteration tending to the sign of the normalized input. -/
def iterP (t : Poly) : ℕ → Poly
  | 0 => 0
  | n+1 => let z := iterP t n
           z + C (1/2 : ℝ) * t * (1-z^2)

/-- The output at sign zero includes equality in the inequality. -/
def gate (r : ℝ) (n : ℕ) (q : Poly) : Poly :=
  let z := iterP (C (scaleP r q)⁻¹ * q) n
  1 + C (1/2 : ℝ) * (z-z^2)

def quad (u : Pt) : Poly := (X true - C u.1)^2 + (X false - C u.2)^2

def factorP (r : ℝ) (n : ℕ) (u v : Pt) (l : ℝ) : Poly :=
  let s := C (l^2) - quad u - quad v
  gate r n s * gate r n (s^2 - 4 * quad u * quad v)

def moment (r : ℝ) (i : ℕ) := (r^(i+1) - (-r)^(i+1)) / (i+1 : ℝ)

def sumP (r : ℝ) (q : Poly) : ℝ :=
  ∑ d ∈ q.support, coeff d q * (moment r (d true) * moment r (d false))

def areaTerm (a b c : ℝ) (n : ℕ) : ℝ :=
  let r := a+b
  sumP r (factorP r n (0,0) (c,0) (a+b) *
    factorP r n (c,0) (apex a b c) (b+c) *
    factorP r n (apex a b c) (0,0) (c+a))

/-- With BC = a, CA = b and AB = c, use the standard placement A = (0,0),
B = (c,0), C above AB. The area is the limit of the explicit coefficient sums. -/
theorem main :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c < a+b → a < b+c → b < c+a →
    0 < (apex a b c).2 ∧ radiusTo (c,0) (apex a b c) = a ∧
    radiusTo (0,0) (apex a b c) = b ∧ radiusTo (0,0) (c,0) = c ∧
    Tendsto (areaTerm a b c) atTop (𝓝 (volume.real (region a b c))) := by sorry

end
end OMA.S_mo_359735_c2
