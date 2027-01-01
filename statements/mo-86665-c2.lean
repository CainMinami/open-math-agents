-- corrects: mo-86665
import Mathlib

/-!
MathOverflow 86665. We use cohomological grading and write products in
composition order (the right factor acts first). The degree n hom module
is the tagged copy of P n inside the coordinate module H. Only restrictions
to those submodules count, including in equality of functors. This avoids
transport along integer equalities. Arbitrary graded modules admit these
coordinates by taking H to be the product of the components, extending
each operation by projection onto its input degrees.
-/
namespace OMA.S_mo_86665_c2

variable (k : Type) [CommRing k]

structure DG where
  Obj : Type
  H : Obj → Obj → Type
  [add : ∀ X Y, AddCommGroup (H X Y)]
  [mod : ∀ X Y, Module k (H X Y)]
  P : ∀ {X Y}, ℤ → Submodule k (H X Y)
  d : ∀ {X Y}, ℤ → H X Y →ₗ[k] H X Y
  one : ∀ X, H X X
  mul : ∀ {X Y Z}, ℤ → ℤ → H Y Z → H X Y → H X Z
  d_mem : ∀ {X Y} (i) (x : H X Y), x ∈ P i → d i x ∈ P (i+1)
  dd : ∀ {X Y} (i) (x : H X Y), x ∈ P i → d (i+1) (d i x) = 0
  one_mem : ∀ X, one X ∈ P 0
  closed : ∀ X, d 0 (one X) = 0
  mul_mem : ∀ {X Y Z} (i j) (x : H Y Z) (y : H X Y),
    x ∈ P i → y ∈ P j → mul i j x y ∈ P (i+j)
  addL : ∀ {X Y Z} (i j) (x x' : H Y Z) (y : H X Y),
    mul i j (x+x') y = mul i j x y + mul i j x' y
  addR : ∀ {X Y Z} (i j) (x : H Y Z) (y y' : H X Y),
    mul i j x (y+y') = mul i j x y + mul i j x y'
  smulL : ∀ {X Y Z} (i j) (a : k) (x : H Y Z) (y : H X Y),
    mul i j (a • x) y = a • mul i j x y
  smulR : ∀ {X Y Z} (i j) (a : k) (x : H Y Z) (y : H X Y),
    mul i j x (a • y) = a • mul i j x y
  left : ∀ {X Y} i (x : H X Y), x ∈ P i → mul 0 i (one Y) x = x
  right : ∀ {X Y} i (x : H X Y), x ∈ P i → mul i 0 x (one X) = x
  assoc : ∀ {W X Y Z} i j l (x : H Y Z) (y : H X Y) (z : H W X),
    x ∈ P i → y ∈ P j → z ∈ P l →
    mul (i+j) l (mul i j x y) z = mul i (j+l) x (mul j l y z)
  deriv : ∀ {X Y Z} i j (x : H Y Z) (y : H X Y), x ∈ P i → y ∈ P j →
    d (i+j) (mul i j x y) = mul (i+1) j (d i x) y +
      (if Even i then mul i (j+1) x (d j y) else -mul i (j+1) x (d j y))

variable {k} (A B : DG k)

instance (X Y : A.Obj) : AddCommGroup (A.H X Y) := A.add X Y
instance (X Y : A.Obj) : Module k (A.H X Y) := A.mod X Y

structure FunDG where
  obj : A.Obj → B.Obj
  map : ∀ {X Y}, ℤ → A.H X Y →ₗ[k] B.H (obj X) (obj Y)
  mem : ∀ {X Y} i (x : A.H X Y), x ∈ A.P i → map i x ∈ B.P i
  chain : ∀ {X Y} i (x : A.H X Y), x ∈ A.P i → map (i+1) (A.d i x) = B.d i (map i x)
  unit : ∀ X, map 0 (A.one X) = B.one (obj X)
  comp : ∀ {X Y Z} i j (x : A.H Y Z) (y : A.H X Y), x ∈ A.P i → y ∈ A.P j →
    map (i+j) (A.mul i j x y) = B.mul i j (map i x) (map j y)

def DG.Cycle {X Y} (i : ℤ) (x : A.H X Y) := x ∈ A.P i ∧ A.d i x = 0

def DG.Boundary {X Y} (i : ℤ) (x : A.H X Y) :=
  ∃ y : A.H X Y, y ∈ A.P (i-1) ∧ A.d (i-1) y = x

def DG.IsoH (X Y : A.Obj) :=
  ∃ (f : A.H X Y) (g : A.H Y X), A.Cycle 0 f ∧ A.Cycle 0 g ∧
    A.Boundary 0 (A.mul 0 0 g f - A.one X) ∧ A.Boundary 0 (A.mul 0 0 f g - A.one Y)

def DG.Concentrated := ∀ {X Y} i (x : A.H X Y), i ≠ 0 → x ∈ A.P i → x = 0

variable {A B}

/-- Injectivity and surjectivity on each cohomology group, in representatives. -/
def FunDG.LocalQI (F : FunDG A B) :=
  (∀ {X Y} i (x : A.H X Y), A.Cycle i x → B.Boundary i (F.map i x) → A.Boundary i x) ∧
  (∀ (X Y : A.Obj) i (y : B.H (F.obj X) (F.obj Y)), B.Cycle i y →
    ∃ x : A.H X Y, A.Cycle i x ∧ B.Boundary i (F.map i x - y))

def FunDG.QuasiEquiv (F : FunDG A B) :=
  F.LocalQI ∧ ∀ Y, ∃ X, B.IsoH (F.obj X) Y

/-- Tabuada trivial fibrations are surjective on objects and surjective
quasi-isomorphisms on all hom complexes. -/
def FunDG.TrivFib (F : FunDG A B) :=
  Function.Surjective F.obj ∧ F.LocalQI ∧
  ∀ (X Y : A.Obj) i (y : B.H (F.obj X) (F.obj Y)), y ∈ B.P i →
    ∃ x : A.H X Y, x ∈ A.P i ∧ F.map i x = y

/-- Left lifting property of the map from the empty dg-category.
The triangle commutes strictly on objects and homogeneous arrows. -/
def DG.Cofibrant (C : DG k) :=
  ∀ (E D : DG k) (p : FunDG E D), p.TrivFib → ∀ F : FunDG C D,
    ∃ G : FunDG C E, (∀ X, p.obj (G.obj X) = F.obj X) ∧
      ∀ {X Y} i (x : C.H X Y), x ∈ C.P i → HEq (p.map i (G.map i x)) (F.map i x)

theorem main : ∀ (R : Type) [CommRing R] (D : DG R), D.Concentrated →
    ∃ C : DG R, C.Concentrated ∧ C.Cofibrant ∧ ∃ F : FunDG C D, F.QuasiEquiv := by sorry

end OMA.S_mo_86665_c2
