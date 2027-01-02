-- corrects: mo-445744
import Mathlib

/-!
# A counterexample to the proposed pattern of colimits

The question is universal in n > m, so it suffices to rule out **every**
such presentation at n = 3 and m = 2. We use ordinary colimits of strict
2-categories and strict 2-functors.

We take the concrete path model of Street's 2-truncated oriental O₂[n]
as definition (Ozornova and Rovelli, Fundamental pushouts of n-complicial
sets, Definition 1.13 and Remark 1.14). The objects are 0,...,n. From l
to r the hom-poset consists of subsets of [l,r] containing both endpoints,
ordered by inclusion. Horizontal composition takes unions. In particular
each triangle inserts a vertex and the two pastings inserting both interior
vertices of the tetrahedron are the same inclusion. This is the quotient
that makes the generating 3-cell an identity, not the 2-skeleton.
In dimensions 0, 1 and 2 the very same construction gives the untruncated
orientals. No data about attachments or universal properties are assumed.
-/

namespace OMA.S_mo_445744_c2

/-- Single-sorted globular convention. Objects and arrows are identified
with their iterated identities. false is horizontal, true is vertical. -/
structure Two where
  Cell : Type
  s : Bool → Cell → Cell
  t : Bool → Cell → Cell
  mul : (i : Bool) → (x y : Cell) → t i x = s i y → Cell

/-- Two category structures, globularity, functoriality of the vertical
boundaries for horizontal composition, and middle-four interchange. -/
structure Strict (C : Two) : Prop where
  st : ∀ i x, C.s i (C.t i x) = C.t i x
  ts : ∀ i x, C.t i (C.s i x) = C.s i x
  src : ∀ i x y h, C.s i (C.mul i x y h) = C.s i x
  tgt : ∀ i x y h, C.t i (C.mul i x y h) = C.t i y
  left : ∀ i x h, C.mul i (C.s i x) x h = x
  right : ∀ i x h, C.mul i x (C.t i x) h = x
  assoc : ∀ i x y z h k p q,
    C.mul i (C.mul i x y h) z p = C.mul i x (C.mul i y z k) q
  ss : ∀ x, C.s false (C.s true x) = C.s false x
  tt : ∀ x, C.t false (C.t true x) = C.t false x
  s₀t₁ : ∀ x, C.s false (C.t true x) = C.s false x
  t₀s₁ : ∀ x, C.t false (C.s true x) = C.t false x
  s₁s₀ : ∀ x, C.s true (C.s false x) = C.s false x
  t₁t₀ : ∀ x, C.t true (C.t false x) = C.t false x
  hsrc : ∀ x y h k, C.s true (C.mul false x y h) =
    C.mul false (C.s true x) (C.s true y) k
  htgt : ∀ x y h k, C.t true (C.mul false x y h) =
    C.mul false (C.t true x) (C.t true y) k
  interchange : ∀ a b c d h k p q u v,
    C.mul true (C.mul false a b h) (C.mul false c d k) u =
    C.mul false (C.mul true a c p) (C.mul true b d q) v

structure Hom (C D : Two) where
  f : C.Cell → D.Cell
  src : ∀ i x, f (C.s i x) = D.s i (f x)
  tgt : ∀ i x, f (C.t i x) = D.t i (f x)
  comp : ∀ i x y h k, f (C.mul i x y h) = D.mul i (f x) (f y) k

def Hom.post {C D E : Two} (F : Hom C D) (G : Hom D E) : Hom C E where
  f x := G.f (F.f x)
  src i x := (congrArg G.f (F.src i x)).trans (G.src i _)
  tgt i x := (congrArg G.f (F.tgt i x)).trans (G.tgt i _)
  comp i x y h k := (congrArg G.f (F.comp i x y h
    ((F.tgt i x).symm.trans ((congrArg F.f h).trans (F.src i y))))).trans (G.comp i _ _ _ k)

/-- A 2-cell is an inclusion of two paths with the same endpoints. -/
structure Path (n : ℕ) where
  l : ℕ
  r : ℕ
  a : Finset ℕ
  b : Finset ℕ
  bound : r ≤ n
  start : l ∈ a
  stop : r ∈ a
  inc : a ⊆ b
  inside : ∀ j ∈ b, l ≤ j ∧ j ≤ r

namespace Path
variable {n : ℕ}

def point (j : ℕ) (h : j ≤ n) : Path n :=
  ⟨j, j, {j}, {j}, h, by simp, by simp, fun _ e => e, by simp⟩

def src (x : Path n) : Path n :=
  ⟨x.l, x.r, x.a, x.a, x.bound, x.start, x.stop, fun _ e => e,
    fun j h => x.inside j (x.inc h)⟩

def tgt (x : Path n) : Path n :=
  ⟨x.l, x.r, x.b, x.b, x.bound, x.inc x.start, x.inc x.stop, fun _ e => e, x.inside⟩

def s : Bool → Path n → Path n
  | false, x => point x.l ((x.inside _ (x.inc x.start)).2.trans x.bound)
  | true, x => src x

def t : Bool → Path n → Path n
  | false, x => point x.r x.bound
  | true, x => tgt x

def mul : (i : Bool) → (x y : Path n) → t i x = s i y → Path n
  | false, x, y, h =>
    have e : x.r = y.l := congrArg Path.l h
    ⟨x.l, y.r, x.a ∪ y.a, x.b ∪ y.b, y.bound,
      Finset.mem_union_left _ x.start, Finset.mem_union_right _ y.stop,
      Finset.union_subset_union x.inc y.inc, by
        intro j hj
        have hx := x.inside _ (x.inc x.start)
        have hy := y.inside _ (y.inc y.start)
        rcases Finset.mem_union.mp hj with hj | hj
        · have := x.inside j hj
          omega
        · have := y.inside j hj
          omega⟩
  | true, x, y, h =>
    have e : x.b = y.a := congrArg Path.a h
    have el : x.l = y.l := by have hl := congrArg Path.l h; exact hl
    have er : x.r = y.r := by have hr := congrArg Path.r h; exact hr
    ⟨x.l, x.r, x.a, y.b, x.bound, x.start, x.stop,
      fun _ hj => y.inc (e ▸ x.inc hj), by rw [el, er]; exact y.inside⟩

end Path

abbrev oriental (n : ℕ) : Two where
  Cell := Path n
  s := Path.s
  t := Path.t
  mul := Path.mul

/-- An arbitrary small graph of strict functors between lower orientals.
Graph diagrams suffice since cocones impose the same equations on paths.
All arrows are allowed, including those that are not simplex operators. -/
structure Diagram where
  I : Type
  edge : I → I → Type
  dim : I → Fin 3
  arrow : ∀ i j, edge i j → Hom (oriental (dim i).val) (oriental (dim j).val)

def Compatible (D : Diagram) (C : Two) (p : ∀ i, Hom (oriental (D.dim i).val) C) : Prop :=
  ∀ i j (e : D.edge i j), (D.arrow i j e).post (p j) = p i

def IsColimit (D : Diagram) (T : Two) : Prop :=
  ∃ p : ∀ i, Hom (oriental (D.dim i).val) T, Compatible D T p ∧
    ∀ C : Two, Strict C → ∀ q : ∀ i, Hom (oriental (D.dim i).val) C,
      Compatible D C q → ∃! f : Hom T C, ∀ i, (p i).post f = q i

/-- Even existence without a canonicity requirement fails for the
2-truncation of the third oriental. -/
theorem main : (∀ n, Strict (oriental n)) ∧
    ¬ ∃ D : Diagram, IsColimit D (oriental 3) := by sorry

end OMA.S_mo_445744_c2
