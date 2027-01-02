-- corrects: mo-298885-c2
import Mathlib

/-!
MathOverflow 298885, https://mathoverflow.net/questions/298885, asks about strict
DG functors with graded natural transformations and the four-generator
presentation of the homotopy localization.

The construction of functors, localization by words and models, and
quasi-equivalences follows mo-298885-c2. Here the base is any commutative ring,
and the input size is universe-polymorphic. A common input universe can contain
objects, Hom modules and the ring at different sizes by lifting them into it.
Homogeneous components are required to form a direct sum. The ambient module
provides coordinates for that sum; only homogeneous elements are used in
the functors, natural transformations and cohomology. The localization uses
the four generators and their differential relations from the question.
-/
namespace OMA.S_mo_298885_c3
noncomputable section

universe u v w z t
variable {K : Type u} [CommRing K]

/-- The sign of an integer degree, defined using powers of the unit −1. -/
def sign (K : Type u) [CommRing K] (n : ℤ) : K :=
  ((-1 : Kˣ) ^ n : Kˣ).val

structure DG.{obj,hom,base} (K : Type base) [CommRing K] where
  O : Type obj
  H : O → O → ModuleCat.{hom} K
  deg : ∀ {X Y}, ℤ → H X Y → Prop
  e : ∀ X, H X X
  d : ∀ {X Y}, H X Y →ₗ[K] H X Y
  c : ∀ {X Y Z}, H Y Z →ₗ[K] H X Y →ₗ[K] H X Z
  zeroD : ∀ {X Y n}, @deg X Y n 0
  addD : ∀ {X Y n} {a b : H X Y}, deg n a → deg n b → deg n (a + b)
  smulD : ∀ {X Y n} (r : K) {a : H X Y}, deg n a → deg n (r • a)
  independentD : ∀ {X Y} (s : Finset ℤ) (a : ℤ → H X Y),
    (∀ n ∈ s, deg n (a n)) → (∑ n ∈ s, a n) = 0 → ∀ n ∈ s, a n = 0
  unitD : ∀ X, deg 0 (e X)
  diffD : ∀ {X Y n} {a : H X Y}, deg n a → deg (n+1) (d a)
  compD : ∀ {X Y Z n m} {a : H Y Z} {b : H X Y},
    deg n a → deg m b → deg (n+m) (c a b)
  dd : ∀ {X Y} (a : H X Y), d (d a) = 0
  de : ∀ X, d (e X) = 0
  left : ∀ {X Y} (a : H X Y), c (e Y) a = a
  right : ∀ {X Y} (a : H X Y), c a (e X) = a
  assoc : ∀ {W X Y Z} (a : H Y Z) (b : H X Y) (t : H W X),
    c (c a b) t = c a (c b t)
  leib : ∀ {X Y Z n} {a : H Y Z} (b : H X Y), deg n a →
    d (c a b) = c (d a) b + sign K n • c a (d b)

structure FunDG (C : DG.{z,v,u} K) (A : DG.{t,w,u} K) where
  obj : C.O → A.O
  map : ∀ {X Y n} (a : C.H X Y), C.deg n a → A.H (obj X) (obj Y)
  grade : ∀ {X Y n} (a : C.H X Y) (h : C.deg n a), A.deg n (map a h)
  add : ∀ {X Y n} (a b : C.H X Y) (h : C.deg n a) (k : C.deg n b),
    map (a+b) (C.addD h k) = map a h + map b k
  smul : ∀ {X Y n} (r : K) (a : C.H X Y) (h : C.deg n a),
    map (r • a) (C.smulD r h) = r • map a h
  unit : ∀ X, map (C.e X) (C.unitD X) = A.e (obj X)
  diff : ∀ {X Y n} (a : C.H X Y) (h : C.deg n a),
    map (C.d a) (C.diffD h) = A.d (map a h)
  comp : ∀ {X Y Z n m} (a : C.H Y Z) (b : C.H X Y) (h : C.deg n a) (k : C.deg m b),
    map (C.c a b) (C.compD h k) = A.c (map a h) (map b k)

structure Arrow (C : DG.{u,u,u} K) where
  X : C.O
  Y : C.O
  f : C.H X Y
  hf : C.deg 0 f
  closed : C.d f = 0

def ExactD (A : DG.{z,v,u} K) {X Y : A.O} (n : ℤ) (x : A.H X Y) : Prop :=
  ∃ s : A.H X Y, A.deg (n-1) s ∧ A.d s = x

def EquivD (A : DG.{z,v,u} K) {X Y : A.O} (x : A.H X Y) : Prop :=
  A.deg 0 x ∧ A.d x = 0 ∧ ∃ y : A.H Y X, A.deg 0 y ∧ A.d y = 0 ∧
    ExactD A 0 (A.c y x - A.e X) ∧ ExactD A 0 (A.c x y - A.e Y)

def IsoD (A : DG.{z,v,u} K) (X Y : A.O) : Prop :=
  ∃ x : A.H X Y, EquivD A x

variable {C : DG.{u,u,u} K}

/-- An interpretation of the original category and four new generators. -/
structure Model (f : Arrow C) where
  A : DG.{u,u,u} K
  F : FunDG C A
  g : A.H (F.obj f.Y) (F.obj f.X)
  r : A.H (F.obj f.X) (F.obj f.X)
  s : A.H (F.obj f.Y) (F.obj f.Y)
  t : A.H (F.obj f.X) (F.obj f.Y)
  hg : A.deg 0 g
  hr : A.deg (-1) r
  hs : A.deg (-1) s
  ht : A.deg (-2) t
  dg : A.d g = 0
  dr : A.d r = A.c g (F.map f.f f.hf) - A.e (F.obj f.X)
  ds : A.d s = A.c (F.map f.f f.hf) g - A.e (F.obj f.Y)
  dt : A.d t = A.c (F.map f.f f.hf) r - A.c s (F.map f.f f.hf)

/-- Coordinates are indexed by interpretations. The homogeneous elements are
the finite linear expressions in the original morphisms and four generators.
Two expressions agree when their evaluations agree in every interpretation. -/
abbrev Coord (f : Arrow C) (X Y : C.O) :=
  (M : Model f) → M.A.H (M.F.obj X) (M.F.obj Y)

inductive Word (f : Arrow C) : ∀ {X Y : C.O}, ℤ → Coord f X Y → Prop
  | old {X Y n} (a : C.H X Y) (h : C.deg n a) :
      Word f (X := X) (Y := Y) n (fun M => M.F.map a h)
  | inv : Word f (X := f.Y) (Y := f.X) 0 (fun M => M.g)
  | rx : Word f (X := f.X) (Y := f.X) (-1) (fun M => M.r)
  | ry : Word f (X := f.Y) (Y := f.Y) (-1) (fun M => M.s)
  | xy : Word f (X := f.X) (Y := f.Y) (-2) (fun M => M.t)
  | zero {X Y n} : Word f (X := X) (Y := Y) n 0
  | sum {X Y n} {a b : Coord f X Y} : Word f n a → Word f n b → Word f n (a+b)
  | scale {X Y n} (r : K) {a : Coord f X Y} : Word f n a → Word f n (r • a)
  | diff {X Y n} {a : Coord f X Y} : Word f n a →
      Word f (X := X) (Y := Y) (n+1) (fun M => M.A.d (a M))
  | prod {X Y Z n m} {a : Coord f Y Z} {b : Coord f X Y} :
      Word f n a → Word f m b →
      Word f (X := X) (Y := Z) (n+m) (fun M => M.A.c (a M) (b M))

def LH (f : Arrow C) : DG.{u,u+1,u} K where
  O := C.O
  H X Y := ModuleCat.of K (Coord f X Y)
  deg := fun {X Y} n a => Word f (X := X) (Y := Y) n a ∧ ∀ M : Model f, M.A.deg n (a M)
  e X M := M.A.e (M.F.obj X)
  d := { toFun := fun a M => M.A.d (a M)
         map_add' := by intros; funext M; exact map_add M.A.d _ _
         map_smul' := by intros; funext M; exact map_smul M.A.d _ _ }
  c := LinearMap.mk₂ K (fun a b M => M.A.c (a M) (b M))
    (by intros; funext M; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intros; funext M; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply])
    (by intros; funext M; simp only [Pi.add_apply, map_add])
    (by intros; funext M; simp only [Pi.smul_apply, map_smul])
  zeroD := ⟨.zero, fun M => M.A.zeroD⟩
  addD h k := ⟨.sum h.1 k.1, fun M => M.A.addD (h.2 M) (k.2 M)⟩
  smulD r := fun {_} h => ⟨.scale r h.1, fun M => M.A.smulD r (h.2 M)⟩
  independentD s a ha hz n hn := by
    funext M
    apply M.A.independentD s (fun i => a i M) (fun i hi => (ha i hi).2 M) _ n hn
    rw [← Finset.sum_apply]
    exact congrFun hz M
  unitD X := by
    refine ⟨?_, fun M => M.A.unitD _⟩
    have he : (fun M : Model f => M.A.e (M.F.obj X)) =
        (fun M : Model f => M.F.map (C.e X) (C.unitD X)) := funext fun M => (M.F.unit X).symm
    rw [he]
    exact .old _ _
  diffD h := ⟨.diff h.1, fun M => M.A.diffD (h.2 M)⟩
  compD h k := ⟨.prod h.1 k.1, fun M => M.A.compD (h.2 M) (k.2 M)⟩
  dd a := funext fun M => M.A.dd (a M)
  de X := funext fun M => M.A.de _
  left a := funext fun M => M.A.left (a M)
  right a := funext fun M => M.A.right (a M)
  assoc a b t := funext fun M => M.A.assoc (a M) (b M) (t M)
  leib b h := funext fun M => M.A.leib (b M) (h.2 M)

/- The full DG subcategory on the strict functors satisfying P. The
degree of a natural transformation determines its Koszul sign. -/
set_option maxHeartbeats 1200000 in
def DGFun (B : DG.{u,v,u} K) (A : DG.{u,u,u} K) (P : FunDG B A → Prop) :
    DG.{max (u+1) v,u,u} K where
  O := ULift.{u+1} {F : FunDG B A // P F}
  H F G := ModuleCat.of K ((X : B.O) → A.H (F.down.val.obj X) (G.down.val.obj X))
  deg := fun {F G} n a => (∀ X, A.deg n (a X)) ∧
    ∀ {X Y m} (b : B.H X Y) (hb : B.deg m b),
      A.c (a Y) (F.down.val.map b hb) =
        sign K (n*m) • A.c (G.down.val.map b hb) (a X)
  e F X := A.e (F.down.val.obj X)
  d := { toFun := fun a X => A.d (a X)
         map_add' := by intros; funext X; exact map_add A.d _ _
         map_smul' := by intros; funext X; exact map_smul A.d _ _ }
  c := LinearMap.mk₂ K (fun a b X => A.c (a X) (b X))
    (by intros; funext X; simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (by intros; funext X; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply])
    (by intros; funext X; simp only [Pi.add_apply, map_add])
    (by intros; funext X; simp only [Pi.smul_apply, map_smul])
  zeroD := by
    intro F G n
    refine ⟨fun _ => A.zeroD, ?_⟩
    intro X Y m b hb
    change A.c 0 (F.down.val.map b hb) = sign K (n*m) • A.c (G.down.val.map b hb) 0
    simp
  addD := by
    intro F G n a b ha hb
    refine ⟨fun X => A.addD (ha.1 X) (hb.1 X), ?_⟩
    intro X Y m t ht
    simp only [Pi.add_apply, map_add, LinearMap.add_apply, ha.2 t ht, hb.2 t ht, smul_add]
  smulD := by
    intro F G n r a ha
    refine ⟨fun X => A.smulD r (ha.1 X), ?_⟩
    intro X Y m t ht
    simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, ha.2 t ht]
    exact smul_comm _ _ _
  independentD := by
    intro F G s a ha hz n hn
    funext X
    apply A.independentD s (fun i => a i X) (fun i hi => (ha i hi).1 X) _ n hn
    rw [← Finset.sum_apply]
    exact congrFun hz X
  unitD := by
    intro F
    refine ⟨fun X => A.unitD _, ?_⟩
    intros
    simp [sign, A.left, A.right]
  diffD := by
    intro F G n a ha
    refine ⟨fun X => A.diffD (ha.1 X), ?_⟩
    intro X Y m b hb
    change A.c (A.d (a Y)) _ = sign K ((n+1)*m) • A.c _ (A.d (a X))
    have h := congrArg A.d (ha.2 b hb)
    rw [A.leib _ (ha.1 Y), map_smul, A.leib _ (G.down.val.grade b hb),
      ← F.down.val.diff b hb, ← G.down.val.diff b hb, ha.2 _ (B.diffD hb),
      smul_add, smul_smul, smul_smul] at h
    have hsign (a b : ℤ) : sign K (a+b) = sign K a * sign K b := by
      simp [sign, zpow_add]
    have hsq : sign K n * sign K n = 1 := by
      change ((-1 : Kˣ) ^ n * (-1 : Kˣ) ^ n).val = 1
      rw [← mul_zpow]
      simp
    have hn : sign K n * sign K (n*(m+1)) = sign K (n*m) := by
      rw [mul_add, mul_one, hsign, mul_left_comm, hsq, mul_one]
    rw [hn, ← hsign, add_comm] at h
    rw [add_mul, one_mul]
    exact add_left_cancel h
  compD := by
    intro F G J n m a b ha hb
    refine ⟨fun X => A.compD (ha.1 X) (hb.1 X), ?_⟩
    intro X Y l t ht
    change A.c (A.c (a Y) (b Y)) _ = sign K ((n+m)*l) • A.c _ (A.c (a X) (b X))
    rw [A.assoc, hb.2 t ht, map_smul, ← A.assoc, ha.2 t ht, map_smul,
      LinearMap.smul_apply, A.assoc, smul_smul]
    simp only [sign, ← Units.val_mul, ← zpow_add, add_mul, add_comm (m*l)]
  dd a := funext fun X => A.dd (a X)
  de F := funext fun X => A.de _
  left a := funext fun X => A.left (a X)
  right a := funext fun X => A.right (a X)
  assoc a b t := funext fun X => A.assoc (a X) (b X) (t X)
  leib b h := funext fun X => A.leib (b X) (h.1 X)

/-- A quasi-equivalence induces isomorphisms on Hom cohomology and is
essentially surjective on the category of degree-zero cohomology. -/
def Quasi {B A : DG.{u+1,u,u} K} (F : FunDG B A) : Prop :=
  (∀ (X Y : B.O) (n : ℤ),
    (∀ (a : B.H X Y) (ha : B.deg n a), B.d a = 0 →
      ExactD A n (F.map a ha) → ExactD B n a) ∧
    (∀ b : A.H (F.obj X) (F.obj Y), A.deg n b → A.d b = 0 →
      ∃ (a : B.H X Y) (ha : B.deg n a), B.d a = 0 ∧ ExactD A n (F.map a ha - b))) ∧
  (∀ Y, ∃ X, IsoD A (F.obj X) Y)

/-- A finite zigzag of quasi-equivalences in either direction. -/
def QuasiEquivalent (B A : DG.{u+1,u,u} K) : Prop :=
  Relation.EqvGen (fun D E : DG.{u+1,u,u} K => ∃ F : FunDG D E, Quasi F) B A

def Inverts (f : Arrow C) (A : DG.{u,u,u} K) (F : FunDG C A) : Prop :=
  EquivD A (F.map f.f f.hf)

theorem main : ∀ (k : Type u) [CommRing k] (B : DG.{u,u,u} k) (f : Arrow B) (A : DG.{u,u,u} k),
    QuasiEquivalent (DGFun B A (Inverts f A)) (DGFun (LH f) A (fun _ => True)) := by sorry

end
end OMA.S_mo_298885_c3
