-- corrects: mo-273664
import Mathlib

/-!
# Which equation of a Butterfly?
https://mathoverflow.net/questions/273664

An implicit real equation for the fixed Euclidean chord, with both endpoint
orders allowed and distinct fixed anchors. Line components are allowed.
The products use univariate real roots without multiplicity. Away from the
anchors, for a proper conic, this is a product of at most four squared-distance residuals.
A parallel or undefined pair of lines contributes the neutral factor 1.

At an anchor the other endpoint lies on AB. Intersect its radius-d circle
with the conic by stereographic projection, using a polynomial of degree
at most four. Include the omitted pole separately. If the polynomial
vanishes identically, the whole circle is available.
-/
namespace OMA.S_mo_273664_c2
noncomputable section
open Polynomial
abbrev Pt := ℝ × ℝ
structure Conic where
  a : ℝ
  h : ℝ
  b : ℝ
  e : ℝ
  f : ℝ
  c : ℝ

def F (q : Conic) (P : Pt) : ℝ :=
  q.a*P.1^2 + 2*q.h*P.1*P.2 + q.b*P.2^2 + q.e*P.1 + q.f*P.2 + q.c

def cross (U V : Pt) : ℝ := U.1*V.2 - U.2*V.1
def normSq2 (U : Pt) : ℝ := U.1^2 + U.2^2

def form (q : Conic) (x y z : ℝ[X]) : ℝ[X] :=
  C q.a*x^2 + 2*C q.h*x*y + C q.b*y^2 + C q.e*x*z + C q.f*y*z + C q.c*z^2

def cut (q : Conic) (A U : Pt) : ℝ[X] :=
  form q (C A.1 + X*C U.1) (C A.2 + X*C U.2) 1

def along (q : Conic) (A U : Pt) (w : Pt → ℝ) : ℝ :=
  ∏ t ∈ (cut q A U).roots.toFinset, w (A + t • U)

def quartic (q : Conic) (G : Pt) (d : ℝ) : ℝ[X] :=
  let z : ℝ[X] := 1 + X^2
  form q (C G.1*z + C d*(1-X^2)) (C G.2*z + 2*C d*X) z

def arcPt (G : Pt) (d t : ℝ) : Pt :=
  (G.1 + d*(1-t^2)/(1+t^2), G.2 + 2*d*t/(1+t^2))

def transverse (V U : Pt) (r : ℝ) : ℝ := if cross V U = 0 then 1 else r

def circleFactor (q : Conic) (G U : Pt) (d : ℝ) : ℝ :=
  let pole : Pt := (G.1-d,G.2)
  if U = 0 then 1 else if quartic q G d = 0 then 0 else
    transverse (pole-G) U (F q pole) *
      ∏ t ∈ (quartic q G d).roots.toFinset, transverse (arcPt G d t-G) U 0

/- If AB is a component, write G = B + s(A-B), J = G + v.
Then F(J) = C + s L where C = F(B+v), L = F(A+v)-C.
We need s nonzero. If neither numerator vanishes identically on the
circle chart, we can avoid their finitely many zeros. Otherwise a chart
solution also works at s = 1. Test the missing direction directly. -/
def component (q : Conic) (A B : Pt) (d : ℝ) : ℝ :=
  let v : Pt := (-d,0)
  let r := F q (B+v)
  let l := F q (A+v) - r
  if quartic q B d ≠ 0 ∧ quartic q A d ≠ quartic q B d then 0 else
  circleFactor q A (A-B) d * transverse v (A-B) (if l = 0 then r else if r = 0 then 1 else 0)

def anchor (q : Conic) (A B : Pt) (d : ℝ) : ℝ :=
  if cut q B (A-B) = 0 then component q A B d
  else along q B (A-B) fun G => circleFactor q G (G-B) d

def sphere (G : Pt) (d : ℝ) : Conic :=
  ⟨1,0,1,-2*G.1,-2*G.2,normSq2 G - d^2⟩

def sweep (q : Conic) (A B Y : Pt) (d : ℝ) : ℝ :=
  along q B (Y-B) fun G =>
    if cut q A (Y-A) = 0 then
      along (sphere G d) A (Y-A) fun J => transverse (J-A) (G-B) 0
    else along q A (Y-A) fun J => transverse (J-A) (G-B) (normSq2 (J-G) - d^2)

def equation (q : Conic) (A B Y : Pt) (d : ℝ) : ℝ :=
  if Y = A then anchor q A B d else if Y = B then anchor q B A d else
  if cut q B (Y-B) ≠ 0 then sweep q A B Y d else
  if cut q A (Y-A) ≠ 0 then sweep q B A Y d else transverse (Y-A) (Y-B) 0

theorem main : ∀ (q : Conic) (A B Y : Pt) (d : ℝ), A ≠ B → 0 < d →
    ((∃ J G : Pt, F q J = 0 ∧ F q G = 0 ∧ normSq2 (J-G) = d^2 ∧
      cross (J-A) (G-B) ≠ 0 ∧ cross (Y-A) (J-A) = 0 ∧ cross (Y-B) (G-B) = 0)
    ↔ equation q A B Y d = 0) := by sorry

end
end OMA.S_mo_273664_c2
