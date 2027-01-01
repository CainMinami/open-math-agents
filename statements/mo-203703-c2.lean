-- corrects: mo-203703
import Mathlib

/-!
# A counterexample for the walking arrow
https://mathoverflow.net/questions/203703

Take the strict 2-category Pos of small posets, monotone maps and pointwise
inequalities. Composition is ordinary composition, monotone in both arguments,
and all parallel 2-cells agree. We prove strict weighted completeness, cartesian
closure of Pos, and failure of exponentials in the underlying lax arrow category.

For a small Cat-weight W only its reachability preorders matter, since the
hom categories are posets. A strict weighted cone consists of monotone families
satisfying equality along every indexing 1-cell. The modification order is
pointwise. There are no additional conditions on 2-cells by local thinness.
We allow arbitrary graphs of 1-cells, so this includes every small strict
2-diagram and weight without requiring their functor laws as hypotheses.
-/

namespace OMA.S_mo_203703_c2

structure Data2 where
  I : Type
  A : I → I → Type
  W : I → Preord.{0}
  D : I → PartOrd.{0}
  w : ∀ {i j}, A i j → (W i →o W j)
  d : ∀ {i j}, A i j → (D i →o D j)

def Cone (B : Data2) (T : PartOrd.{0}) :=
  { s : ∀ i, B.W i →o T →o B.D i //
    ∀ i j (a : B.A i j) x t, B.d a (s i x t) = s j (B.w a x) t }

instance (B : Data2) (T : PartOrd.{0}) : PartialOrder (Cone B T) := by
  unfold Cone
  infer_instance

/-- Composition with the limiting cone induces an isomorphism of hom categories. -/
def CompletePos : Prop :=
  ∀ B : Data2, ∃ (L : PartOrd.{0}) (p : Cone B L), ∀ T : PartOrd.{0},
    ∃ e : (T →o L) ≃o Cone B T, ∀ f i x t, (e f).val i x t = p.val i x (f t)

/-- Pos has the singleton and product orders as finite products.
The exponential order is the pointwise order on monotone maps. -/
def ClosedPos : Prop :=
  ∀ T X Y : PartOrd.{0}, ∃ e : (T × X →o Y) ≃o (T →o X →o Y),
    ∀ f t x, e f t x = f (t, x)

structure Arrow where
  dom : PartOrd.{0}
  cod : PartOrd.{0}
  map : dom →o cod

/-- The comparison cell has direction Y.map ∘ u ≤ v ∘ X.map. -/
structure Square (X Y : Arrow) where
  u : X.dom →o Y.dom
  v : X.cod →o Y.cod
  cell : ∀ x, Y.map (u x) ≤ v (X.map x)

def Square.thenMap {X Y Z : Arrow} (f : Square X Y) (g : Square Y Z) : Square X Z :=
  ⟨g.u.comp f.u, g.v.comp f.v, fun x => (g.cell (f.u x)).trans (g.v.mono (f.cell x))⟩

instance : CategoryTheory.Category Arrow where
  Hom := Square
  id _ := ⟨OrderHom.id, OrderHom.id, fun _ => le_rfl⟩
  comp := Square.thenMap
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def tensor (X Y : Arrow) : Arrow :=
  ⟨PartOrd.of (X.dom × Y.dom), PartOrd.of (X.cod × Y.cod), X.map.prodMap Y.map⟩

def first (X Y : Arrow) : Square (tensor X Y) X :=
  ⟨OrderHom.fst, OrderHom.fst, fun _ => le_rfl⟩

def second (X Y : Arrow) : Square (tensor X Y) Y :=
  ⟨OrderHom.snd, OrderHom.snd, fun _ => le_rfl⟩

def Products : Prop :=
  ∀ X Y Z : Arrow, Function.Bijective (fun f : Square Z (tensor X Y) =>
    (f.thenMap (first X Y), f.thenMap (second X Y)))

def whisker {Z E : Arrow} (f : Square Z E) (X : Arrow) :
    Square (tensor Z X) (tensor E X) :=
  ⟨f.u.prodMap OrderHom.id, f.v.prodMap OrderHom.id, fun z => ⟨f.cell z.1, le_rfl⟩⟩

/-- The universal property of evaluation in the ordinary underlying category. -/
def HasExponential (X Y : Arrow) : Prop :=
  ∃ (E : Arrow) (ev : Square (tensor E X) Y), ∀ Z : Arrow,
    Function.Bijective (fun f : Square Z E => (whisker f X).thenMap ev)

theorem main : CompletePos ∧ ClosedPos ∧ Products ∧
    ¬ (∀ X Y : Arrow, HasExponential X Y) := by sorry

end OMA.S_mo_203703_c2
