-- corrects: mo-445748
import Mathlib

/-!
MathOverflow 445748, https://mathoverflow.net/questions/445748

We ask for the counterexample in the last sentence, in dimension three.
We use a combinatorial closed 3-manifold and cochain representatives throughout.
In fact we ask for a one-vertex ordered Δ-complex. An affirmative answer gives
a negative answer to the primitivity question even for connected 3-manifolds.

There are n tetrahedra, 2n triangles and n+1 edges. Each face identification
preserves the displayed local ordering, so no edge is glued to itself backwards.
The link tests below are the usual closed 3-manifold criterion in this model.
Each triangle occurs twice. Each edge link is a nonempty connected union of
intervals with endpoints paired, hence a circle. The sole vertex link is thus
a closed connected surface. It has 2(n+1) vertices (edge ends), 6n edges and
4n triangles, so its Euler characteristic is 2 and it is a sphere.

The sign local system is identified with the orientation system by requiring
a twisted fundamental cycle with unit coefficient on every tetrahedron.
All cochains use the first vertex for the coefficient fibre. We spell out
cocycles and equality modulo coboundaries so no cohomology computations are
assumed. Divisibility by two is witnessed integrally, which also exhibits
the reduction of the square as a coboundary modulo two.
-/

namespace OMA.S_mo_445748_c2

abbrev Edge (n : ℕ) := Fin (n + 1)
abbrev Face (n : ℕ) := Fin (2 * n)
abbrev Sides (A : Type) := A × A × A

/-- Triangle edges in order 01, 02, 12. Tetrahedron faces in order 123, 023, 013, 012. -/
structure Gluing (n : ℕ) where
  edges : Face n → Sides (Edge n)
  faces : Fin n → Face n × Face n × Face n × Face n

variable {n : ℕ} (M : Gluing n)

/-- The two descriptions of each of the six tetrahedron edges agree. -/
def Fits {A : Type} (s : Face n → Sides A) (t : Fin n) : Prop :=
  let (a,b,c,d) := M.faces t
  (s c).1 = (s d).1 ∧ (s b).1 = (s d).2.1 ∧ (s b).2.1 = (s c).2.1 ∧
  (s a).1 = (s d).2.2 ∧ (s a).2.1 = (s c).2.2 ∧ (s a).2.2 = (s b).2.2

/-- A label on the vertices of the edge links constant along every interval
is constant on each link. The first clause excludes unused edge names. -/
def CircleLinks : Prop :=
  (∀ e : Edge n, ∃ f, (M.edges f).1 = e ∨ (M.edges f).2.1 = e ∨ (M.edges f).2.2 = e) ∧
  ∀ s : Face n → Sides ℕ, (∀ t, Fits M s t) →
    ∃ k : Edge n → ℕ, ∀ f, s f =
      (k (M.edges f).1, k (M.edges f).2.1, k (M.edges f).2.2)

/-- A label on edge ends constant along each corner of every triangle is constant. -/
def ConnectedLink : Prop :=
  ∀ p q : Edge n → ℕ, (∀ f, let (x,y,z) := M.edges f
                            p x = p y ∧ q x = p z ∧ q y = q z) →
    ∃ k, ∀ e, p e = k ∧ q e = k

/-- Signed face incidences of the twisted top chain. Only deleting vertex 0
requires transport, along edge 01 of the tetrahedron. -/
def incidence (w : Edge n → ℤ) (u : Fin n → ℤ) (t : Fin n) (i : Fin 4) :
    Face n × Bool :=
  let (a,b,c,d) := M.faces t
  ![(a, decide (0 < w (M.edges d).1 * u t)), (b, decide (0 < -u t)),
    (c, decide (0 < u t)), (d, decide (0 < -u t))] i

/-- A one-vertex closed triangulated 3-manifold with orientation character w.
The two inverse identities pair each triangle with exactly one positive and
one negative incidence, simultaneously checking closedness and orientation. -/
def ClosedThreeManifold (w : Edge n → ℤ) : Prop :=
  0 < n ∧ (∀ t, Fits M M.edges t) ∧ CircleLinks M ∧ ConnectedLink M ∧
  (∀ e, w e = 1 ∨ w e = -1) ∧
  (∀ f, let (x,y,z) := M.edges f
        w x * w z = w y) ∧
  ∃ u : Fin n → ℤ, (∀ t, u t = 1 ∨ u t = -1) ∧
    ∃ inv : Face n → Bool → Fin n × Fin 4,
      (∀ t i, let j := incidence M w u t i
              inv j.1 j.2 = (t,i)) ∧
      (∀ f b, let j := inv f b
              incidence M w u j.1 j.2 = (f,b))

/-- Cocycles representing H¹(M, ℤ with orientation twist w). -/
def TwistedCocycle (w a : Edge n → ℤ) : Prop :=
  ∀ f, let (x,y,z) := M.edges f
       a x + w x * a z = a y

/-- With one vertex a twisted 0-cochain is a single integer v. -/
def Primitive (w a : Edge n → ℤ) : Prop :=
  ∀ m : ℤ, 1 < m → ∀ b : Edge n → ℤ, TwistedCocycle M w b →
    ¬ ∃ v : ℤ, ∀ e, a e = m * b e + (w e - 1) * v

/-- Alexander–Whitney square, transporting the second factor along 01.
Multiplication identifies the tensor square of the orientation system with ℤ. -/
def cupSquare (w a : Edge n → ℤ) (f : Face n) : ℤ :=
  let (x,_,z) := M.edges f
  a x * (w x * a z)

def coboundary (h : Edge n → ℤ) (f : Face n) : ℤ :=
  let (x,y,z) := M.edges f
  h z - h y + h x

def IntegralCocycle (c : Face n → ℤ) : Prop :=
  ∀ t, let (i,j,k,l) := M.faces t
       c i - c j + c k - c l = 0

theorem main :
    ∃ (n : ℕ) (M : Gluing n) (w a : Edge n → ℤ),
      ClosedThreeManifold M w ∧ TwistedCocycle M w a ∧ Primitive M w a ∧
      IntegralCocycle M (cupSquare M w a) ∧
      (¬ ∃ h, cupSquare M w a = coboundary M h) ∧
      ∃ (c : Face n → ℤ) (h : Edge n → ℤ), IntegralCocycle M c ∧
        ∀ f, cupSquare M w a f = 2 * c f + coboundary M h f := by sorry

end OMA.S_mo_445748_c2
