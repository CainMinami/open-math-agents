-- corrects: mo-407270
import Mathlib

/-!
MathOverflow 407270 asks for an interesting fundamental group for DG categories.
We take the pointed space of objects and equivalences, i.e. the core of the DG
nerve. We use its edge and triangle description (Kerodon §2.5.4, with
cohomological indexing). Only the 2-skeleton enters the fundamental group.
The triangle law below characterizes multiplication and the commuting square
characterizes change of basepoint. No Morita invariance is intended.

A small DG category over ℤ is given using the direct sum of all degrees
in each Hom complex. Composition is written in path order, with the tensor
factors in path order as well.
-/
namespace OMA.S_mo_407270_c2

structure DG where
  Obj : Type
  Hom : Obj → Obj → Type
  [ab : ∀ X Y, AddCommGroup (Hom X Y)]
  grade : ∀ X Y, ℤ → AddSubgroup (Hom X Y)
  independent : ∀ X Y, iSupIndep (grade X Y)
  exhaustive : ∀ X Y, iSup (grade X Y) = ⊤
  d : ∀ {X Y}, Hom X Y →+ Hom X Y
  shift : ∀ {X Y i} {f : Hom X Y}, f ∈ grade X Y i → d f ∈ grade X Y (i+1)
  square : ∀ {X Y} (f : Hom X Y), d (d f) = 0
  unit : ∀ X, Hom X X
  degree : ∀ X, unit X ∈ grade X X 0
  closed : ∀ X, d (unit X) = 0
  mul : ∀ {X Y Z}, Hom X Y →+ Hom Y Z →+ Hom X Z
  graded : ∀ {X Y Z i j} {f : Hom X Y} {g : Hom Y Z},
    f ∈ grade X Y i → g ∈ grade Y Z j → mul f g ∈ grade X Z (i+j)
  left : ∀ {X Y} (f : Hom X Y), mul (unit X) f = f
  right : ∀ {X Y} (f : Hom X Y), mul f (unit Y) = f
  assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    mul (mul f g) h = mul f (mul g h)
  leibniz : ∀ {X Y Z i} {f : Hom X Y} (g : Hom Y Z), f ∈ grade X Y i →
    d (mul f g) = mul (d f) g + (if Even i then mul f (d g) else -mul f (d g))

instance (C : DG) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) := C.ab X Y

namespace DG
variable (C : DG)
def Edge (X Y : C.Obj) := {f : C.Hom X Y // f ∈ C.grade X Y 0 ∧ C.d f = 0}

variable {C} {X Y Z : C.Obj}
def stationary (X : C.Obj) : C.Edge X X := ⟨C.unit X, C.degree X, C.closed X⟩

def join (f : C.Edge X Y) (g : C.Edge Y Z) : C.Edge X Z :=
  ⟨C.mul f.val g.val, C.graded f.property.1 g.property.1, by
    rw [C.leibniz _ f.property.1, f.property.2, g.property.2]
    simp⟩

def Homotopic (f g : C.Edge X Y) : Prop :=
  ∃ h : C.Hom X Y, h ∈ C.grade X Y (-1) ∧ C.d h = f.val - g.val

def Triangle (f : C.Edge X Y) (g : C.Edge Y Z) (k : C.Edge X Z) : Prop :=
  Homotopic (join f g) k

def EquivalenceEdge (f : C.Edge X Y) : Prop :=
  ∃ g : C.Edge Y X, Triangle f g (stationary X) ∧ Triangle g f (stationary Y)

abbrev H (C : DG) (X Y : C.Obj) := Quot (@Homotopic C X Y)
def cls (f : C.Edge X Y) : C.H X Y := Quot.mk _ f

def Loop (C : DG) (X : C.Obj) :=
  {a : C.H X X // ∃ f : C.Edge X X, EquivalenceEdge f ∧ cls f = a}

def loop (f : C.Edge X X) (hf : EquivalenceEdge f) : C.Loop X :=
  ⟨cls f, f, hf, rfl⟩

end DG
open DG

theorem main : ∀ C : DG,
    (∀ {X Y : C.Obj} (f g : C.Edge X Y), cls f = cls g ↔ Homotopic f g) ∧
    ∃ groups : ∀ X : C.Obj, Group (C.Loop X),
      (∀ (X : C.Obj) (f g k : C.Edge X X)
        (hf : EquivalenceEdge f) (hg : EquivalenceEdge g) (hk : EquivalenceEdge k),
        loop f hf * loop g hg = loop k hk ↔ Triangle f g k) ∧
      (∀ {X Y : C.Obj} (u : C.Edge X Y), EquivalenceEdge u →
        ∃ e : C.Loop X ≃* C.Loop Y,
          ∀ (f : C.Edge X X) (g : C.Edge Y Y)
            (hf : EquivalenceEdge f) (hg : EquivalenceEdge g),
            e (loop f hf) = loop g hg ↔ Homotopic (join f u) (join u g)) := by sorry

end OMA.S_mo_407270_c2
