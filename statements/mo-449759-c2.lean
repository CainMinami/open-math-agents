-- corrects: mo-449759
import Mathlib

/-!
# The semigroup of a given hat tiling as a concrete transformation semigroup

https://mathoverflow.net/questions/449759

Coordinates are in the basis (1,0), (1/2,√3/2) of the Euclidean plane.
The cyclic outline is Craig Kaplan's hat_outline in isohedral/hatviz,
geometry.js. We allow both chiralities and arbitrary global orientations.
The metric condition on differences of corners makes the two frame vectors
a rigid image of the basis. The filled polygon is triangulated below.

The answer uses a board for T itself and one board for each possible deletion
of a single tile. A generator moves between two hats if a common translation
puts three specified corners of each among the corners of the respective
board tiles. There is no oracle for legal finite patterns in the generators.
Multiplication is ordinary relational composition, right factor first.

We specify an isomorphism by its map on representatives, with exact kernel,
range and multiplication, including the zero cases. As in the standard
Kellendonk–Lawson convention, the output of a successful product is the
left factor's output. The displayed formula in the post appears to have
p₁ in place of p₂ there. We also compute that literal operation and show
that it fails associativity on every hat tiling.

Every generating set (even with zero available) must contain every distinct
two-tile move, including the singleton tests. There are infinitely many
such moves because the source permits disconnected patterns.
-/

namespace OMA.S_mo_449759_c2

noncomputable section

abbrev V := ℝ × ℝ
abbrev Idx := Fin 13

def vertex : Idx → ℤ × ℤ :=
  ![(0,0), (-1,-1), (0,-2), (2,-2), (2,-1), (4,-2), (5,-1),
    (4,0), (3,0), (2,2), (0,3), (0,2), (-1,2)]

def sq (z : V) : ℝ := z.1^2 + z.1*z.2 + z.2^2

def dist2 (i j : Idx) : ℤ :=
  let z := vertex i - vertex j
  z.1^2 + z.1*z.2 + z.2^2

def offset (u v : V) (i : Idx) : V :=
  (vertex i).1 • u + (vertex i).2 • v

structure Hat where
  o : V
  u : V
  v : V
  rigid : ∀ i j, sq (offset u v i - offset u v j) = (dist2 i j : ℝ)

def corner (a : Hat) (i : Idx) := a.o + offset a.u a.v i

def triangles : List (Idx × Idx × Idx) :=
  [(11,12,0), (0,1,2), (0,2,3), (11,0,3), (10,11,3), (10,3,4),
   (9,10,4), (8,9,4), (7,8,4), (6,7,4), (5,6,4)]

def region (a : Hat) : Set V :=
  {z | ∃ i j k, (i,j,k) ∈ triangles ∧
    z ∈ convexHull ℝ ({corner a i, corner a j, corner a k} : Set V)}

def Tiling (T : Set Hat) : Prop :=
  (∀ z, ∃ a ∈ T, z ∈ region a) ∧
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (interior (region a)) (interior (region b))

def move (d : V) (a : Hat) : Hat := {a with o := d + a.o}

/-- Three corner probes, tested against the unordered set of all corners. -/
def probes (d : V) (a b : Hat) : Prop :=
  (d + corner a 1 ∈ Set.range (corner b)) ∧
  (d + corner a 6 ∈ Set.range (corner b)) ∧
  (d + corner a 3 ∈ Set.range (corner b))

abbrev Board := Hat × Option Hat
abbrev Rel := Board → Board → Prop

def available (T : Set Hat) (h : Option Hat) (a : Hat) := a ∈ T ∧ h ≠ some a

def step (T : Set Hat) (x y : Hat) : Rel := fun s t =>
  s.2 = t.2 ∧ available T s.2 s.1 ∧ available T s.2 t.1 ∧
  ∃ d, probes d x s.1 ∧ probes d y t.1

def zero : Rel := fun _ _ => False
def mul (r l : Rel) : Rel := fun s t => ∃ m, l s m ∧ r m t

/-- The proposed concrete semigroup, specified entirely by two-tile moves. -/
inductive Generated (T : Set Hat) : Rel → Prop
  | null : Generated T zero
  | edge (x y : Hat) : x ∈ T → y ∈ T → Generated T (step T x y)
  | prod {r l} : Generated T r → Generated T l → Generated T (mul r l)

/-- Words in an arbitrary generating set, allowing the zero constant. -/
inductive Word (G : Set Rel) : Rel → Prop
  | null : Word G zero
  | letter {r} : r ∈ G → Word G r
  | prod {r l} : Word G r → Word G l → Word G (mul r l)

/-- Retain the intermediate tile as output, as printed in the question. -/
def printed (r l : Rel) : Rel := fun s t => l s t ∧ ∃ u, r t u

structure Patch where
  src : Hat
  dst : Hat
  tiles : Set Hat

def legal (T : Set Hat) (p : Patch) :=
  p.tiles.Finite ∧ p.tiles ⊆ T ∧ p.src ∈ p.tiles ∧ p.dst ∈ p.tiles

def translate (d : V) (p : Patch) : Patch :=
  ⟨move d p.src, move d p.dst, move d '' p.tiles⟩

def align (T : Set Hat) (p q : Patch) (d e : V) :=
  (translate d p).tiles ⊆ T ∧ (translate e q).tiles ⊆ T ∧ move d p.src = move e q.dst

def glue (p q : Patch) (d e : V) : Patch :=
  ⟨move e q.src, move d p.dst, (translate d p).tiles ∪ (translate e q).tiles⟩

theorem main :
    (∀ (d : V) (a b : Hat), probes d a b ↔ move d a = b) ∧
    ∀ T : Set Hat, Tiling T →
    (∀ G : Set Rel, (∀ r, Word G r ↔ Generated T r) →
      G.Infinite ∧ ∀ x ∈ T, ∀ y ∈ T, step T x y ∈ G) ∧
    (∃ r l, Generated T r ∧ Generated T l ∧
      printed (printed r l) r ≠ printed r (printed l r)) ∧
    ∃ F : Patch → Rel,
      (∀ r, Generated T r ↔ r = zero ∨ ∃ p, legal T p ∧ F p = r) ∧
      (∀ r, Generated T r → ∀ s t u, r s t → r s u → t = u) ∧
      (∀ p, legal T p → F p ≠ zero ∧
        F ⟨p.dst, p.src, p.tiles⟩ = fun s t => F p t s) ∧
      (∀ x ∈ T, ∀ y ∈ T, F ⟨x,y,{x,y}⟩ = step T x y) ∧
      ∀ p q, legal T p → legal T q →
        (F p = F q ↔ ∃ d, translate d p = q) ∧
        (mul (F p) (F q) = zero ↔ ¬ ∃ d e, align T p q d e) ∧
        (printed (F p) (F q) = zero ↔ ¬ ∃ d e, align T p q d e) ∧
        (∀ d e, align T p q d e →
          legal T (glue p q d e) ∧ mul (F p) (F q) = F (glue p q d e) ∧
          printed (F p) (F q) = F {glue p q d e with dst := move d p.src}) := by
  sorry

end

end OMA.S_mo_449759_c2
