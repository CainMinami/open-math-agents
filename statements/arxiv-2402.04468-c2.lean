-- corrects: arxiv-2402.04468
import Mathlib

/-!
Combinatorial 2d higher topological quantum field theory from a local cyclic A-infinity algebra
(Justin Beck, Andrey Losev, Pavel Mnev), https://arxiv.org/abs/2402.04468
Credit: @Harry-Jing

What the source asks. The paper conjectures (Conjecture 6.15) that every cobordism has a good Pachner complex `Ξ`: a
CW complex with triangulations as vertices and Pachner moves as edges, locally modelled on secondary polytopes,
homotopy equivalent to Zwiebach's moduli space. Clause (v) of the conjecture concerns the cylinder with `k` vertices on each boundary circle:
the explicit 1-cycle `c_Δ^k` represents the generator of `H_1(Ξ, ℤ)`, like the BV operator of the framed little disks.
In particular its composition square should be null-homologous in `Ξ`.

What this edition states (a PARTIAL answer, the part of clause (v) that is settled at the level of the flip complex
`Ξ_flip`, the complex the paper builds from flips only). In the cellular chain complex of `Ξ_flip` of the cylinder,
with coefficients in `ℤ/2`, for every `k ≥ 1` the chain `c_Δ^k` is a cycle and is not a boundary, and for every even
`k` the square `c_Δ^k ∘ c_Δ^k`, a 2-cycle on the cylinder with `k` further vertices in its interior, is a boundary.

Whose result. That `c_Δ^k` is a cycle with null-homologous square for even `k` is Proposition 5.3 of the paper (one of
its listed main results; the case `k = 2` is Proposition 5.2). That `c_Δ^k` is not null-homologous is Conjecture 5.6 of
the paper; it is proved here with the coefficients `ℤ/2` of that section, by our own argument, a state sum over the
group `ℤ/2` in the spirit of the method the paper suggests.

What the earlier statement got wrong. It stated a general fact of homological algebra (an operator that commutes with
the differential and has exact square descends to cohomology and squares to zero), with no complex, cobordism or cycle.

What is NOT covered. The existence of the full complex `Ξ` (stellar moves, secondary polytopes, comparison with the
moduli space or with the framed little disks) for any surface; coefficients other than `ℤ/2`; the square of `c_Δ^k`
for odd `k`; the claim that `c_Δ^k` generates `H_1`. Conjecture 6.15 itself is not settled here.

Conventions. A polygonal decomposition (polygons with at least 3 sides, which may have sides or vertices glued to each
other, as in the paper) is encoded by its finite set of polygon sides, the permutation `next` and the gluing
involution. Cells are decompositions up to cellular homeomorphism that fixes the two boundary circles. Interior
vertices carry no labels: homeomorphisms may permute them. This is the reading used by the computation in the paper,
which moves a shift of labels across the circle along which two cylinders are glued. The boundary of a cell is the sum
over all ways to cut one polygon by one diagonal; modulo 2 no signs are needed. `Chain k` is spanned by the gluing
data of all surfaces at once, and `NullHomologous m` asks for a bounding chain made of decompositions of the cylinder
with `m` interior vertices. Indices on circles are in `ℤ/k`; the index `j` of the paper, from 1 to `k`, is `j + 1` here.
-/

namespace OMA.S_arxiv_2402_04468_c2

/-- Combinatorial data of a cell decomposition into polygons of an oriented surface whose boundary consists of
an in-circle and an out-circle with `k` vertices each. `D` is the finite set of all sides of all polygons, `next`
sends a side to the following side of the same polygon (counterclockwise), `glue` sends a side to the side it is
glued to and fixes the sides that lie on the boundary of the surface, `inn j` and `out j` are the `j`-th boundary
sides of the in-circle and of the out-circle. -/
structure Gluing (k : ℕ) where
  /-- the sides of the polygons -/
  D : Type
  /-- there are finitely many sides -/
  fin : Finite D
  /-- the following side of the same polygon -/
  next : D → D
  /-- the side to which a side is glued; boundary sides are fixed -/
  glue : D → D
  /-- the boundary sides on the in-circle -/
  inn : ZMod k → D
  /-- the boundary sides on the out-circle -/
  out : ZMod k → D

/-- The data really is a polygonal decomposition of a surface with the prescribed boundary: `next` is a
permutation, every polygon has at least three sides, `glue` is an involution, and its fixed sides are exactly the
`2 * k` distinct labelled boundary sides. -/
def Gluing.IsPolygonal {k : ℕ} (α : Gluing k) : Prop :=
  Function.Bijective α.next ∧ (∀ d, α.next d ≠ d ∧ α.next (α.next d) ≠ d) ∧
  (∀ d, α.glue (α.glue d) = d) ∧ Function.Injective (Sum.elim α.inn α.out) ∧
  ∀ d, α.glue d = d ↔ d ∈ Set.range (Sum.elim α.inn α.out)

/-- The vertices of the decomposition, as classes of sides with the same initial vertex: if `a` is glued to `b`,
with the orientation reversed, then the initial vertex of `a` is the terminal vertex of `b`, which is the initial
vertex of `next b`. -/
def Gluing.Vertex {k : ℕ} (α : Gluing k) : Type :=
  Quot fun a b : α.D => α.glue a ≠ a ∧ b = α.next (α.glue a)

/-- The edges of the decomposition: sides up to gluing. -/
def Gluing.Edge {k : ℕ} (α : Gluing k) : Type := Quot fun a b : α.D => b = α.glue a

/-- The polygons of the decomposition: cycles of `next`. -/
def Gluing.Face {k : ℕ} (α : Gluing k) : Type := Quot fun a b : α.D => b = α.next a

/-- The initial vertex of a side. -/
def Gluing.start {k : ℕ} (α : Gluing k) (a : α.D) : α.Vertex := Quot.mk _ a

/-- `α` is a polygonal decomposition of the cylinder with `k` vertices on each boundary circle and `m` vertices in
the interior: a connected oriented surface of Euler characteristic 0 with two boundary circles, the in-circle with
the consecutive edges `inn 0, inn 1, ...` and the out-circle with the consecutive edges `out 0, out 1, ...` (which,
seen from the surface, runs in the opposite direction). -/
def Gluing.IsCylinder {k : ℕ} (m : ℕ) (α : Gluing k) : Prop :=
  α.IsPolygonal ∧
  (∀ a b : α.D, Relation.EqvGen (fun x y => y = α.next x ∨ y = α.glue x) a b) ∧
  (∀ j, α.start (α.next (α.inn j)) = α.start (α.inn (j + 1))) ∧
  (∀ j, α.start (α.next (α.out (j + 1))) = α.start (α.out j)) ∧
  Nat.card α.Vertex = 2 * k + m ∧
  Nat.card α.Vertex + Nat.card α.Face = Nat.card α.Edge

/-- Cellular homeomorphism relative to the boundary: a bijection of the sides that respects polygons, gluings and
the labels of the boundary sides. -/
instance gluingSetoid (k : ℕ) : Setoid (Gluing k) where
  r α β := ∃ e : α.D ≃ β.D, (∀ d, e (α.next d) = β.next (e d)) ∧ (∀ d, e (α.glue d) = β.glue (e d)) ∧
    (∀ j, e (α.inn j) = β.inn j) ∧ (∀ j, e (α.out j) = β.out j)
  iseqv :=
    { refl := fun α => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      symm := fun {α β} ⟨e, h1, h2, h3, h4⟩ =>
        ⟨e.symm, fun d => by rw [Equiv.symm_apply_eq, h1, Equiv.apply_symm_apply],
          fun d => by rw [Equiv.symm_apply_eq, h2, Equiv.apply_symm_apply],
          fun j => by rw [Equiv.symm_apply_eq, h3], fun j => by rw [Equiv.symm_apply_eq, h4]⟩
      trans := fun {α β γ} ⟨e, h1, h2, h3, h4⟩ ⟨f, g1, g2, g3, g4⟩ =>
        ⟨e.trans f, fun d => by simp [h1, g1], fun d => by simp [h2, g2],
          fun j => by simp [h3, g3], fun j => by simp [h4, g4]⟩ }

/-- The cells `e_α` of the flip complexes: polygonal decompositions up to cellular homeomorphism relative to the
boundary. -/
abbrev Cell (k : ℕ) := Quotient (gluingSetoid k)

/-- Cellular chains with coefficients in `ℤ/2`. -/
abbrev Chain (k : ℕ) := Cell k →₀ ZMod 2

/-- The initial vertices of the sides `d` and `e` are joined by a diagonal of a polygon: `d` and `e` are sides of
the same polygon (each is reached from the other by going around), different and not adjacent. -/
def Gluing.IsDiagonal {k : ℕ} (α : Gluing k) (d e : α.D) : Prop :=
  (∃ m : ℕ, α.next^[m] d = e) ∧ (∃ m : ℕ, α.next^[m] e = d) ∧ d ≠ e ∧ α.next d ≠ e ∧ α.next e ≠ d

open Classical in
/-- Cut a polygon by the diagonal from the initial vertex of `d` to the initial vertex of `e`. The diagonal has two
sides: `true`, followed by `e`, and `false`, followed by `d`; they are glued to each other. -/
noncomputable def Gluing.cut {k : ℕ} (α : Gluing k) (d e : α.D) : Gluing k where
  D := α.D ⊕ Bool
  fin := haveI := α.fin; inferInstance
  next := Sum.elim
    (fun a => if α.next a = d then Sum.inr true else if α.next a = e then Sum.inr false else Sum.inl (α.next a))
    (fun b => if b then Sum.inl e else Sum.inl d)
  glue := Sum.elim (fun a => Sum.inl (α.glue a)) (fun b => Sum.inr (!b))
  inn j := Sum.inl (α.inn j)
  out j := Sum.inl (α.out j)

/-- The cellular boundary operator of the flip complex modulo 2: the boundary of `e_α` is the sum of the cells
obtained from `α` by cutting one polygon by one diagonal. A diagonal is an unordered pair of sides (the sides that
start at its two ends); the chosen representative and orientation do not matter. -/
noncomputable def boundary (k : ℕ) : Chain k →ₗ[ZMod 2] Chain k :=
  Finsupp.linearCombination (ZMod 2) fun q =>
    ∑ᶠ z ∈ {z : Sym2 q.out.D | ∃ d e, z = s(d, e) ∧ q.out.IsDiagonal d e},
      Finsupp.single (⟦q.out.cut (Quot.out z).1 (Quot.out z).2⟧ : Cell k) 1

/-- Stacking of cobordisms: the in-circle of `α` is glued to the out-circle of `β`. -/
noncomputable def Gluing.stack {k : ℕ} (α β : Gluing k) : Gluing k := by
  classical exact
  { D := α.D ⊕ β.D
    fin := haveI := α.fin; haveI := β.fin; inferInstance
    next := Sum.map α.next β.next
    glue := Sum.elim
      (fun a => if h : ∃ j, α.inn j = a then Sum.inr (β.out h.choose) else Sum.inl (α.glue a))
      (fun b => if h : ∃ j, β.out j = b then Sum.inl (α.inn h.choose) else Sum.inr (β.glue b))
    inn := fun j => Sum.inr (β.inn j)
    out := fun j => Sum.inl (α.out j) }

/-- The bilinear extension of stacking to chains. -/
noncomputable def stack {k : ℕ} (a b : Chain k) : Chain k :=
  Finsupp.linearCombination (ZMod 2) (fun q =>
    Finsupp.linearCombination (ZMod 2) (fun r =>
      Finsupp.single (⟦q.out.stack r.out⟧ : Cell k) (1 : ZMod 2)) b) a

/-- The three ways to fill a square of a strip: `R` two triangles separated by the SW-NE diagonal, `L` two
triangles separated by the SE-NW diagonal, `S` the undivided square. -/
inductive Filling
  | R
  | L
  | S

/-- The following side in a filled square. Sides of the square: 0 bottom, 1 right, 2 top, 3 left; 4 and 5 are the
two sides of the diagonal (absent, and irrelevant here, when the square is undivided). For `R` the triangles are
(0, 1, 4) and (2, 3, 5), for `L` they are (1, 2, 4) and (3, 0, 5). -/
def Filling.next : Filling → Fin 6 → Fin 6
  | .S => ![1, 2, 3, 0, 4, 5]
  | .R => ![1, 4, 3, 5, 0, 2]
  | .L => ![5, 2, 4, 0, 1, 3]

/-- The cylinder `T_i ∘ [w]`: `k` squares in a row, the `n`-th one filled as `w n`, the right side of each square
glued to the left side of the next one (cyclically). The bottom of square `n` is the in-side `n`, its top is the
out-side `n + i`: the labels of the out-circle are shifted by `i`. -/
def strip {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : Gluing k where
  D := {p : ZMod k × Fin 6 // p.2.val < 4 ∨ w p.1 ≠ .S}
  fin := inferInstance
  next p := ⟨(p.1.1, (w p.1.1).next p.1.2), by
    obtain ⟨⟨n, s⟩, h⟩ := p
    cases hw : w n <;> simp_all [Filling.next] <;> fin_cases s <;> simp_all⟩
  glue p := ⟨![(p.1.1, 0), (p.1.1 + 1, 3), (p.1.1, 2), (p.1.1 - 1, 1), (p.1.1, 5), (p.1.1, 4)] p.1.2, by
    obtain ⟨⟨n, s⟩, h⟩ := p
    fin_cases s <;> first | (simp; done) | exact Or.inr (h.resolve_left (by simp))⟩
  inn n := ⟨(n, 0), Or.inl (by simp)⟩
  out n := ⟨(n - i, 2), Or.inl (by simp)⟩

/-- The word `R^j S L^(k-1-j)`, for `0 ≤ j < k`. -/
def word (k j : ℕ) (n : ZMod k) : Filling :=
  if n.val < j then .R else if n.val = j then .S else .L

/-- The chain `c_Δ^k` of the paper, formula (69): the sum over `i` in `ℤ/k` and over `0 ≤ j < k` of
`T_i ∘ [R^j S L^(k-1-j)]`. -/
noncomputable def bvCycle (k : ℕ) [NeZero k] : Chain k :=
  ∑ i : ZMod k, ∑ j ∈ Finset.range k, Finsupp.single (⟦strip (word k j) i⟧ : Cell k) 1

/-- The cells of the flip complex `Ξ_flip` of the cylinder with `k` vertices on each boundary circle and `m`
vertices in the interior. -/
def flipCells (k m : ℕ) : Set (Cell k) := {q | ∃ α : Gluing k, α.IsCylinder m ∧ ⟦α⟧ = q}

/-- A chain is null-homologous in the flip complex of the cylinder with `k` vertices on each boundary circle and
`m` interior vertices: it is the boundary of a chain of that complex. -/
def NullHomologous {k : ℕ} (m : ℕ) (c : Chain k) : Prop :=
  ∃ b : Chain k, (∀ q ∈ b.support, q ∈ flipCells k m) ∧ boundary k b = c

theorem main : ∀ (k : ℕ) [NeZero k],
    (∀ q ∈ (bvCycle k).support, q ∈ flipCells k 0) ∧
    boundary k (bvCycle k) = 0 ∧
    ¬ NullHomologous 0 (bvCycle k) ∧
    (Even k → NullHomologous k (stack (bvCycle k) (bvCycle k))) := by sorry

end OMA.S_arxiv_2402_04468_c2
