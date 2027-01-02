-- corrects: arxiv-2104.02766
import Mathlib

/-!
Triangulation independence of the ground-state space of the Hopf-algebraic higher Kitaev model,
in the case of the crossed module `Fun(X) → ℂG`, https://arxiv.org/abs/2104.02766
Credit: @Harry-Jing

Vincent Koppen, João Faria Martins and Paul Purdon Martin, *Exactly solvable models for 2+1D
topological phases derived from crossed modules of semisimple Hopf algebras*, attach to a crossed
module of semisimple Hopf algebras and a triangulated surface a commuting-projector Hamiltonian, and
ask whether its ground-state space is independent of the triangulation.

This edition is a partial answer: it states the positive answer which the paper itself gives for
the model with `E = Y = 1` (its section on the `(G,1,X,1)`-case): a finite group `G` acts by
automorphisms on a finite group `X`, and the crossed module is `Fun(X) → ℂG`. This is the coupling
of the Kitaev quantum double model of `G` with the Potts model on `X`. For any two triangulations
`K`, `L` of one surface `S`, each with any total order on its vertices, the ground-state spaces are
isomorphic complex vector spaces. The result is that of Koppen, Faria Martins and Martin (the
theorem on the ground-state space of the `(G,1,X,1)`-model, deduced there from the classification
theorem of Brown and Higgins).

The earlier statement only said that the vertex gauge transformations act on fully flat colourings
of an unspecified combinatorial datum; it had no surface, no triangulation, no ground-state space
and no comparison of two triangulations.

NOT covered: crossed modules of semisimple Hopf algebras in general (this is open in the paper), the
cases `(G,E,X,1)` with `E` nontrivial and `(1,1,X,Y)` which the paper also settles, the
identification of the ground-state space with the free vector space on homotopy classes of maps to a
classifying space, the naturality of the isomorphism, and the existence of a TQFT.

Conventions. A surface is a space `S` with an atlas modelled on the Euclidean plane; it is compact
and Hausdorff as soon as it has a triangulation. A triangulation is a finite geometric simplicial
complex of dimension at most two in some Euclidean space (Mathlib `Geometry.SimplicialComplex`:
simplices meet in common faces) with a homeomorphism of its underlying space onto `S`. As in the
paper, edges are oriented increasingly and each triangle is based at its least vertex. The total
state space `ℂG^{⊗ edges} ⊗ Fun(X)^{⊗ triangles}` is taken, as in the paper, as the free vector
space on the pairs of labellings (edges by `G`, triangles by `X`), and the projectors are the
explicit ones of that section. The paper fixes an orientation of the surface, which only serves to
name the left and right triangle at an edge and the sense of rotation around a triangle; these
projectors do not depend on it, so no orientation is assumed. The ground-state space is the space of
vectors fixed by all vertex, edge and plaquette projectors, which the paper shows to be the kernel of
the Hamiltonian, the sum of all `1 - projector`.
-/

namespace OMA.S_arxiv_2104_02766_c2

open scoped Classical in
/-- A triangulation of a space `S`, with a total order on the set of vertices: a finite geometric
simplicial complex with simplices of dimension at most two, in some Euclidean space, and a
homeomorphism from the union of its simplices onto `S`. -/
structure Triangulation (S : Type) [TopologicalSpace S] where
  /-- dimension of the ambient Euclidean space -/
  n : ℕ
  /-- the simplicial complex -/
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))
  /-- there are finitely many simplices -/
  finite_faces : complex.faces.Finite
  /-- the simplices are vertices, edges and triangles -/
  card_le : ∀ s ∈ complex.faces, s.card ≤ 3
  /-- the identification of the underlying space with `S` -/
  homeo : complex.space ≃ₜ S
  /-- the total order on the set of vertices -/
  order : LinearOrder complex.vertices

namespace Triangulation

variable {S : Type} [TopologicalSpace S] (T : Triangulation S)

/-- The set `L⁰` of vertices. -/
abbrev Vertex : Type := T.complex.vertices

/-- The chosen total order on the vertices. -/
instance : LinearOrder T.Vertex := T.order

open scoped Classical in
/-- The set `L¹` of edges, each oriented from its smaller to its larger vertex. -/
structure Edge where
  /-- starting vertex -/
  src : T.Vertex
  /-- target vertex -/
  tgt : T.Vertex
  lt : src < tgt
  mem : ({src.1, tgt.1} : Finset (EuclideanSpace ℝ (Fin T.n))) ∈ T.complex.faces

open scoped Classical in
/-- The set `L²` of plaquettes (triangles), with vertices `a < b < c`; the base-point is `a`. -/
structure Plaquette where
  /-- least vertex, the base-point -/
  a : T.Vertex
  /-- middle vertex -/
  b : T.Vertex
  /-- greatest vertex -/
  c : T.Vertex
  hab : a < b
  hbc : b < c
  mem : ({a.1, b.1, c.1} : Finset (EuclideanSpace ℝ (Fin T.n))) ∈ T.complex.faces

variable {T}

/-- The edge from `a` to `b` of a triangle `a < b < c`. -/
def Plaquette.ab (P : T.Plaquette) : T.Edge :=
  ⟨P.a, P.b, P.hab, T.complex.down_closed P.mem (by intro x; simp; tauto) (by simp)⟩

/-- The edge from `b` to `c` of a triangle `a < b < c`. -/
def Plaquette.bc (P : T.Plaquette) : T.Edge :=
  ⟨P.b, P.c, P.hbc, T.complex.down_closed P.mem (by intro x; simp; tauto) (by simp)⟩

/-- The edge from `a` to `c` of a triangle `a < b < c`. -/
def Plaquette.ac (P : T.Plaquette) : T.Edge :=
  ⟨P.a, P.c, P.hab.trans P.hbc,
    T.complex.down_closed P.mem (by intro x; simp; tauto) (by simp)⟩

/-- The three edges in the boundary of a triangle. -/
def Plaquette.boundary (P : T.Plaquette) : Set T.Edge := {P.ab, P.bc, P.ac}

variable (T) in
/-- An `(A,B)`-colouring: a labelling of the edges by `A` and of the triangles by `B`. -/
abbrev Colouring (A B : Type) : Type := (T.Edge → A) × (T.Plaquette → B)

section Model

variable {G X : Type} [Group G] [Group X] [MulDistribMulAction G X]

/-- The product of the edge labels around the boundary of `P`, from the base-point to itself. -/
def holBoundary (F : T.Colouring G X) (P : T.Plaquette) : G :=
  F.1 P.ab * F.1 P.bc * (F.1 P.ac)⁻¹

open scoped Classical in
/-- For an edge `t` of `P`, the product of the edge labels along the path in the boundary of `P`
from the base-point to the starting vertex of `t` which does not pass through `t`. The path is
constant when `t` starts at the base-point; otherwise `t` is the edge `bc`, and the path is `ab`. -/
noncomputable def hol (F : T.Colouring G X) (P : T.Plaquette) (t : T.Edge) : G :=
  if t.src = P.a then 1 else F.1 P.ab

/-- Flatness of a colouring at a triangle. -/
def FlatAtPlaquette (F : T.Colouring G X) (P : T.Plaquette) : Prop := holBoundary F P = 1

/-- Flatness of a colouring at an edge `t`: the labels of the triangles which have `t` in their
boundary agree after transport to the starting vertex of `t`. -/
def FlatAtEdge (F : T.Colouring G X) (t : T.Edge) : Prop :=
  ∀ P Q : T.Plaquette, t ∈ P.boundary → t ∈ Q.boundary →
    (hol F P t)⁻¹ • F.2 P = (hol F Q t)⁻¹ • F.2 Q

open scoped Classical in
/-- The vertex operator `V_v^g` on colourings. -/
noncomputable def vertexAct (v : T.Vertex) (g : G) (F : T.Colouring G X) : T.Colouring G X :=
  (fun t => if v = t.src then g * F.1 t else if v = t.tgt then F.1 t * g⁻¹ else F.1 t,
    fun P => if v = P.a then g • F.2 P else F.2 P)

variable (T G X) in
/-- The total state space: the free complex vector space on the set of `(G,X)`-colourings. -/
abbrev StateSpace : Type := T.Colouring G X →₀ ℂ

/-- The vertex operator `V_v^g` on the total state space. -/
noncomputable def vertexOp (v : T.Vertex) (g : G) : T.StateSpace G X →ₗ[ℂ] T.StateSpace G X :=
  Finsupp.lmapDomain ℂ ℂ (vertexAct v g)

/-- The vertex projector `V_v`, the average of the vertex operators `V_v^g` over `g` in `G`. -/
noncomputable def vertexProj [Fintype G] (v : T.Vertex) :
    T.StateSpace G X →ₗ[ℂ] T.StateSpace G X :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, vertexOp v g

open scoped Classical in
/-- The edge projector `E_t`: a colouring is fixed if it is flat at `t` and is sent to zero
otherwise. -/
noncomputable def edgeProj (t : T.Edge) : T.StateSpace G X →ₗ[ℂ] T.StateSpace G X :=
  Finsupp.linearCombination ℂ
    (fun F : T.Colouring G X => if FlatAtEdge F t then Finsupp.single F 1 else 0)

open scoped Classical in
/-- The plaquette projector `F_P`: a colouring is fixed if it is flat at `P` and is sent to zero
otherwise. -/
noncomputable def plaquetteProj (P : T.Plaquette) : T.StateSpace G X →ₗ[ℂ] T.StateSpace G X :=
  Finsupp.linearCombination ℂ
    (fun F : T.Colouring G X => if FlatAtPlaquette F P then Finsupp.single F 1 else 0)

variable (T G X) in
/-- The ground-state space: the vectors fixed by all vertex, edge and plaquette projectors. -/
noncomputable def groundStateSpace [Fintype G] : Submodule ℂ (T.StateSpace G X) :=
  (⨅ v : T.Vertex, LinearMap.eqLocus (vertexProj v) LinearMap.id) ⊓
    (⨅ t : T.Edge, LinearMap.eqLocus (edgeProj t) LinearMap.id) ⊓
      (⨅ P : T.Plaquette, LinearMap.eqLocus (plaquetteProj P) LinearMap.id)

end Model

end Triangulation

theorem main : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (G X : Type) [Group G] [Fintype G] [Group X] [Fintype X] [MulDistribMulAction G X]
    (K L : Triangulation S),
    Nonempty (K.groundStateSpace G X ≃ₗ[ℂ] L.groundStateSpace G X) := by sorry

end OMA.S_arxiv_2104_02766_c2
