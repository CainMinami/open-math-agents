-- corrects: mo-261265
import Mathlib

/-!
MathOverflow 261265. The coordinate dictionary for ordinary ideal triangulations
in the positive surface cluster ensemble, with boundary edges allowed.
We use developed quadrilaterals, so vertices in the universal cover can be
distinct even for a single cusp. The statement is about coordinate changes,
not uniformization or the construction of the Teichmüller moduli space.
-/
namespace OMA.S_mo_261265_c2
noncomputable section
open Real
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n
abbrev Mat (n : ℕ) := Edge n → Edge n → ℤ

structure Seed (n : ℕ) where
  B : Mat n
  A : Edge n → ℝ
  X : Edge n → ℝ

def pos (z : ℤ) := max z 0

def mutateB (B : Mat n) (k i j : Edge n) : ℤ :=
  if i = k ∨ j = k then -B i j else
    B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)

/-- A monomial evaluated in logarithmic coordinates. -/
def pairLog (v : Edge n → ℤ) (A : Edge n → ℝ) : ℝ :=
  ∑ j, (v j : ℝ) * log (A j)

/-- Ordinary positive A and X mutation. For b = Bᵢₖ the X multiplier
is Xₖ^[b]₊ (1 + Xₖ)^(-b), evaluated via exp and log.
Only internal edges carry X coordinates. -/
def mutate (internal : Edge n → Prop) [DecidablePred internal]
    (s : Seed n) (k : Edge n) : Seed n where
  B := mutateB s.B k
  A i := if i = k then
    (exp (pairLog (fun j => pos (s.B k j)) s.A) +
     exp (pairLog (fun j => pos (-s.B k j)) s.A)) / s.A k else s.A i
  X i := if internal i then
      if i = k then (s.X k)⁻¹ else
        s.X i * exp ((pos (s.B i k) : ℝ) * log (s.X k) -
          (s.B i k : ℝ) * log (1 + s.X k))
    else 1

/-- The canonical ensemble map p, independent of hyperbolic geometry. -/
def ensemble (B : Mat n) (A : Edge n → ℝ) (i : Edge n) :=
  exp (pairLog (B i) A)

/-- The decoration weight is the inverse square root of horocycle diameter. -/
structure Point where
  x : ℝ
  w : ℝ
  hw : 0 < w

/-- Penner lambda length for ordered endpoints. -/
def lam (u v : Point) := (v.x - u.x) * u.w * v.w

structure Quad (n : ℕ) where
  u : Point
  v : Point
  w : Point
  z : Point
  uv : u.x < v.x
  vw : v.x < w.x
  wz : w.x < z.x
  a : Edge n
  b : Edge n
  c : Edge n
  d : Edge n

/-- Signed distance of the perpendicular feet after sending u,w to 0,∞. -/
def shear (q : Quad n) :=
  log (((q.z.x - q.u.x) / (q.z.x - q.w.x)) /
       ((q.v.x - q.u.x) / (q.w.x - q.v.x)))

def hit (i j : Edge n) : ℤ := if j = i then 1 else 0

def Quad.plus (q : Quad n) (j : Edge n) := hit q.b j + hit q.d j
def Quad.minus (q : Quad n) (j : Edge n) := hit q.a j + hit q.c j

/-- Local data of a decorated ideal triangulation. Each interior edge
has a developed star with consistent lengths on all identified sides.
Signed adjacency counts the oriented corners of its two triangles. -/
structure Chart (n : ℕ) (internal : Edge n → Prop) where
  len : Edge n → ℝ
  positive : ∀ i, 0 < len i
  star : Edge n → Quad n
  B : Mat n
  skew : ∀ i j, B i j = -B j i
  corners : ∀ i, internal i → ∀ j, B i j = (star i).plus j - (star i).minus j
  diag : ∀ i, internal i → len i = lam (star i).u (star i).w
  sideA : ∀ i, internal i → len (star i).a = lam (star i).u (star i).v
  sideB : ∀ i, internal i → len (star i).b = lam (star i).v (star i).w
  sideC : ∀ i, internal i → len (star i).c = lam (star i).w (star i).z
  sideD : ∀ i, internal i → len (star i).d = lam (star i).u (star i).z

variable {I : Edge n → Prop}

def corner (a b i j : Edge n) := hit a i * hit b j - hit b i * hit a j

/-- Geometric diagonal exchange in an ordinary (unfolded) flip.
Opposite sides may coincide. Adjacent sides of opposite incidence
must be disjoint to exclude cancellation at the flipped edge.
Away from the diagonal remove the two old triangle corners and insert
the two new ones. No A or X exchange relation is assumed. -/
structure Flip (T U : Chart n I) (k : Edge n) : Prop where
  inside : I k
  ordinary : ∀ j, (T.star k).plus j = 0 ∨ (T.star k).minus j = 0
  fixed : ∀ j, j ≠ k → U.len j = T.len j
  other : U.len k = lam (T.star k).v (T.star k).z
  rotateP : (U.star k).plus = (T.star k).minus
  rotateM : (U.star k).minus = (T.star k).plus
  replaceCorners : ∀ i j, i ≠ k → j ≠ k →
    let q := T.star k
    U.B i j = T.B i j - corner q.b q.a i j - corner q.d q.c i j +
      corner q.a q.d i j + corner q.c q.b i j

inductive Flips : Chart n I → List (Edge n) → Chart n I → Prop
  | nil (T) : Flips T [] T
  | cons {T U V k ks} : Flip T U k → Flips U ks V → Flips T (k :: ks) V

variable [DecidablePred I]

def geometricSeed (T : Chart n I) : Seed n where
  B := T.B
  A := T.len
  X i := if I i then exp (shear (T.star i)) else 1

/-- On every chart the ensemble map forgets the decoration and gives
exponentiated shears. Along every finite flip path the abstract cluster
mutations recover the geometric coordinates of the final triangulation. -/
theorem main :
    ∀ (m : ℕ) (J : Edge m → Prop) [DecidablePred J] (T : Chart m J),
      (∀ i, J i → ensemble T.B T.len i = exp (shear (T.star i))) ∧
      ∀ (ks : List (Edge m)) (U : Chart m J), Flips T ks U →
        ks.foldl (mutate J) (geometricSeed T) = geometricSeed U := by sorry

end
end OMA.S_mo_261265_c2
