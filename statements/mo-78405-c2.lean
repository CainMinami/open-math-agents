-- corrects: mo-78405
import Mathlib

/-!
# A Category of Knot Diagrams
https://mathoverflow.net/questions/78405/a-category-of-knot-diagrams

The first question has a standard construction: take the free category on the
quiver of individual smoothings. We compare this with literal composable lists,
keeping the order even when two resolutions commute on objects. The result
works for every choice of diagram representation and elementary arrows, and
is instantiated here on oriented planar link diagrams with ordered crossings.

For the bibliographic questions, compare Lomonaco and Kauffman, *Quantum knots
and mosaics* for the tiles, and Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, §§2, 8 for the resolution cube and the category of links and
link cobordisms (one may restrict objects to knots). Neither reference is
claimed to use exactly KD. A saddle between complete resolutions is different
from resolving an outstanding crossing. Literature usage is not a Lean claim.
-/

namespace OMA.S_mo_78405_c2
open CategoryTheory

abbrev Cell := ℤ × ℤ
abbrev Port := Fin 4

/-- East, north, west, south in cyclic order. -/
def neighbor (p : Cell) (i : Port) : Cell :=
  p + (![ (1,0), (0,1), (-1,0), (0,-1) ] : Fin 4 → Cell) i

inductive Tile where
  | blank
  | arc (i j : Port) (distinct : i < j)
  | turns (choice : Bool)
  | cross (horizontalOver : Bool)

def Tile.mate (t : Tile) (i : Port) : Option Port :=
  match t with
  | .blank => none
  | .arc a b _ => if i = a then some b else if i = b then some a else none
  | .turns b => some ((if b then 1 else 3) - i)
  | .cross _ => some (i + 2)

/-- Finite planar mosaic. Every occupied port joins its neighbor and the
arrows agree along each strand. Crossingless circles and links are allowed. -/
structure Diagram where
  tile : Cell → Tile
  finite : {p | tile p ≠ .blank}.Finite
  order : List Cell
  once : order.Nodup
  crossings : ∀ p, p ∈ order ↔ ∃ b, tile p = .cross b
  incoming : Cell → Port → Bool
  unused : ∀ p i, (tile p).mate i = none → incoming p i = false
  strand : ∀ p i j, (tile p).mate i = some j → incoming p i ≠ incoming p j
  joins : ∀ p i, (tile p).mate i ≠ none →
    (tile (neighbor p i)).mate (i + 2) ≠ none ∧
    incoming p i ≠ incoming (neighbor p i) (i + 2)

/-- Resolve the specified crossing by either adjacent pairing. As the two
Bar-Natan resolutions need not both inherit strand directions, the target
carries a compatible orientation of the resolved picture. -/
structure Smoothing (D E : Diagram) where
  index : Fin D.order.length
  choice : Bool
  picture : E.tile = Function.update D.tile (D.order.get index) (.turns choice)
  remaining : E.order = D.order.eraseIdx index.val

instance : Quiver Diagram := ⟨Smoothing⟩

/-- Store source and target with each step. -/
abbrev Step (V : Type) [Quiver.{0} V] := Σ x y : V, (x ⟶ y)

variable {V : Type} [Quiver.{0} V]

/-- Chronological lists checked for matching endpoints. -/
inductive Legal (x : V) : V → List (Step V) → Prop
  | empty : Legal x x []
  | append {y z : V} {l : List (Step V)} (h : Legal x y l) (e : y ⟶ z) :
      Legal x z (l ++ [⟨y,z,e⟩])

abbrev Sequence (x y : V) := {l : List (Step V) // Legal x y l}

/-- An identity-on-objects isomorphism specified on hom sets, plus the
free extension property for assigning morphisms to individual moves. -/
def FreePresentation (W : Type) [Quiver.{0} W] : Prop :=
  (∃ F : ∀ x y : W, Quiver.Path x y ≃ Sequence x y,
    (∀ x, (F x x .nil).val = []) ∧
    (∀ (x y : W) (e : x ⟶ y), (F x y e.toPath).val = [⟨x,y,e⟩]) ∧
    (∀ (x y z : W) (p : Quiver.Path x y) (q : Quiver.Path y z),
      (F x z (p.comp q)).val = (F x y p).val ++ (F y z q).val)) ∧
  (∀ (C : Type) [Category.{0} C] (f : W ⥤q C),
    ∃! G : Paths W ⥤ C, Paths.of W ⋙q G.toPrefunctor = f)

theorem main : FreePresentation Diagram ∧
    ∀ (W : Type) [Quiver.{0} W], FreePresentation W := by sorry

end OMA.S_mo_78405_c2
