-- corrects: mo-338317
import Mathlib

/-!
# Primitive representation by fourth powers under Gauss composition

Stanley Yao Xiao, https://mathoverflow.net/questions/338317

We use the integral duplication formula for Gauss composition. If a ≠ 0,
g = gcd(a,b), A = a/g and au+bv = g, the square has coefficients
(A², b-2Avc, c(gu+cv²)). In ideal notation, with t = (b+√D)/2, the products
a, t, t²/a have coordinates (g,0), (vc,A), (-uc,b/g) in the normalized
square basis A, t/A-vc. The minors are a,b,c, so primitivity gives the
whole lattice.
Equivalently the bilinear substitution for direct composition is
(gX+vcY-ucZ, AY+(b/g)Z), where X=xx', Y=xy'+yx', Z=yy'. Its determinant
in either argument is the original form evaluated at the other, and the
duplicate on the resulting pair is the product of the two original values.
This description also makes sense for split discriminants.

We range over all primitive roots with nonzero leading coefficient. A root
with zero leading coefficient can be changed by a proper substitution to
one with nonzero leading coefficient. For negative discriminant, allowing
negative definite roots adds nothing since (-a,b,-c) has the same square.
The fourth power is obtained by applying duplication twice. Proper changes
of variables preserve primitive representation, so there is no need to
enumerate representatives of the output class.

For each D search nonnegative pairs (u,v) in increasing order of u+v until
Aux holds. Existence and correctness for *any* such pair are part of main.
The remaining test searches a,b with a² ≤ |D|+1, |b| ≤ |a|, recovering c
from the discriminant. For f = (A,B,C) the identity
(2Ax+By)² = D y² + 4Am gives at most two candidate abscissae for each y.
Each candidate is checked exactly, including the gcd condition.
-/

namespace OMA.S_mo_338317_c2

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.disc (q : Form) : ℤ := q.b ^ 2 - 4 * q.a * q.c

def Form.eval (q : Form) (x y : ℤ) : ℤ := q.a*x^2 + q.b*x*y + q.c*y^2

def Form.content (q : Form) : ℕ := Int.gcd (Int.gcd q.a q.b : ℤ) q.c

def Form.dup (q : Form) : Form :=
  let g : ℤ := Int.gcd q.a q.b
  let A := q.a / g
  let u := Int.gcdA q.a q.b
  let v := Int.gcdB q.a q.b
  ⟨A^2, q.b - 2*A*v*q.c, q.c*(g*u + q.c*v^2)⟩

def FourthRep (D m : ℤ) : Prop :=
  ∃ q : Form, q.disc = D ∧ q.content = 1 ∧ q.a ≠ 0 ∧
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ q.dup.dup.eval x y = m

def Aux (D : ℤ) (u v : ℕ) : Prop :=
  D ≤ 0 ∨ D = (v : ℤ)^2 ∨ (2 ≤ u ∧ (u : ℤ)^2 - D*(v : ℤ)^2 = 1)

def box (K : ℤ) : List ℤ :=
  (List.range (2*K+1).toNat).map fun i : ℕ => (i : ℤ) - K

def yBound (f : Form) (m v : ℤ) : ℤ :=
  let N := ((4*f.a*m).natAbs : ℤ)
  if f.disc = v^2 then N else Int.sqrt (N*(v^2+1))

def vectorTest (f : Form) (m v : ℤ) : Bool :=
  (box (yBound f m v)).any fun y =>
    let z := Int.sqrt (f.disc*y^2 + 4*f.a*m)
    [z,-z].any fun t =>
      let x := (t-f.b*y)/(2*f.a)
      decide (Int.gcd x y = 1 ∧ f.eval x y = m)

def test (D m : ℤ) (v : ℕ) : Bool :=
  (box (Int.sqrt ((D.natAbs : ℤ)+1))).any fun a =>
    (box a.natAbs).any fun b =>
      let q : Form := ⟨a,b,(b^2-D)/(4*a)⟩
      decide (a ≠ 0 ∧ q.disc = D ∧ q.content = 1) && vectorTest q.dup.dup m v

theorem main : ∀ D m : ℤ, 0 < m →
    (∃ u v : ℕ, Aux D u v) ∧
    ∀ u v : ℕ, Aux D u v → (FourthRep D m ↔ test D m v = true) := by sorry

end OMA.S_mo_338317_c2
