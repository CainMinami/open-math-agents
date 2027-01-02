import OMAStatements.S_mo_452511_c2
open CategoryTheory MonoidalCategory OMA.S_mo_452511_c2
namespace Twist
inductive B where
  | e | s
open B
def mul : B → B → B
  | e, x => x
  | s, e => s
  | s, s => e

structure Arr (x y : B) where
  eq : x = y
  val : ℤ

theorem ext {x y : B} {f g : Arr x y} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

instance catB : Category.{0} B where
  Hom := Arr
  id _ := ⟨rfl, 0⟩
  comp f g := ⟨f.eq.trans g.eq, f.val + g.val⟩
  id_comp := by intros; apply ext; exact zero_add _
  comp_id := by intros; apply ext; exact add_zero _
  assoc := by intros; apply ext; exact add_assoc _ _ _

def iso {x y : B} (h : x = y) : x ≅ y where
  hom := ⟨h, 0⟩
  inv := ⟨h.symm, 0⟩
  hom_inv_id := by apply ext; rfl
  inv_hom_id := by apply ext; rfl

instance ms : MonoidalCategoryStruct B where
  tensorObj := mul
  tensorUnit := e
  whiskerLeft x {_ _} f := ⟨congrArg (mul x) f.eq, f.val⟩
  whiskerRight f y := ⟨congrArg (fun x => mul x y) f.eq, f.val⟩
  associator x y z := iso (by cases x <;> cases y <;> cases z <;> rfl)
  leftUnitor x := iso rfl
  rightUnitor x := iso (by cases x <;> rfl)

theorem vc {x y z : B} (f : x ⟶ y) (g : y ⟶ z) : Arr.val (f ≫ g) = f.val + g.val := rfl
theorem vi (x : B) : Arr.val (𝟙 x) = 0 := rfl
theorem vl (x : B) {y z : B} (f : y ⟶ z) : Arr.val (x ◁ f) = f.val := rfl
theorem vr {y z : B} (f : y ⟶ z) (x : B) : Arr.val (f ▷ x) = f.val := rfl
theorem vt {x y z w : B} (f : x ⟶ y) (g : z ⟶ w) : Arr.val (f ⊗ₘ g) = f.val + g.val := rfl
theorem va (x y z : B) : Arr.val (α_ x y z).hom = 0 := rfl
theorem vu (x : B) : Arr.val (λ_ x).hom = 0 := rfl
theorem vw (x : B) : Arr.val (ρ_ x).hom = 0 := rfl


instance mon : MonoidalCategory B where
  tensorHom_def := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  id_tensorHom_id := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  tensorHom_comp_tensorHom := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  whiskerLeft_id := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  id_whiskerRight := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  associator_naturality := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  leftUnitor_naturality := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  rightUnitor_naturality := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  pentagon := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  triangle := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel

instance sym : SymmetricCategory B where
  braiding x y := iso (by change mul x y = mul y x; cases x <;> cases y <;> rfl)
  braiding_naturality_right := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  braiding_naturality_left := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  hexagon_forward := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  hexagon_reverse := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel
  symmetry := by
    intros; apply Twist.ext
    simp only [vc, vi, vl, vr, vt, va, vu, vw, iso, add_zero, zero_add] <;> first | rfl | abel

def shift (x : B) : B ⥤ B where
  obj := mul x
  map f := ⟨congrArg (mul x) f.eq, f.val⟩
  map_id := by intros; apply ext; rfl
  map_comp := by intros; apply ext; rfl

def move {x y : B} (p : x = y) (k : ℤ) : shift x ⟶ shift y where
  app z := ⟨congrArg (fun t => mul t z) p, k⟩
  naturality := by intros; apply ext; exact add_comm _ _

def action : B ⥤ B ⥤ B where
  obj := shift
  map f := move f.eq f.val
  map_id := by intro; ext1; funext z; apply ext; rfl
  map_comp := by intros; ext1; funext z; apply ext; rfl

def internal : Bᵒᵖ ⥤ B ⥤ B where
  obj x := shift x.unop
  map f := move f.unop.eq.symm f.unop.val
  map_id := by intro; ext1; funext z; apply ext; rfl
  map_comp := by intros; ext1; funext z; apply ext; exact add_comm _ _

theorem balance (a x y : B) : a = mul x y ↔ mul a x = y := by
  cases a <;> cases x <;> cases y <;> simp [mul]

def adj (a x y : B) : (a ⟶ h internal x y) ≃ (mul a x ⟶ y) where
  toFun f := ⟨(balance a x y).mp f.eq, f.val⟩
  invFun f := ⟨(balance a x y).mpr f.eq, f.val⟩
  left_inv _ := by apply ext; rfl
  right_inv _ := by apply ext; rfl

def closed : Closure internal where
  un := adj
  par := by intros; apply ext; rfl
  src := by intros; apply ext; exact add_comm _ _
  tgt := by intros; apply ext; rfl

def regular : ClosedModule action internal where
  un := adj
  par := by intros; apply ext; rfl
  src := by intros; apply ext; exact add_comm _ _
  tgt := by intros; apply ext; rfl
  l x := iso rfl
  a u v x := iso (by cases u <;> cases v <;> cases x <;> rfl)
  l_nat := by intros; apply ext; exact add_comm _ _
  a_nat_x := by intros; apply ext; exact add_comm _ _
  a_nat_u := by intros; apply ext; exact add_comm _ _
  a_nat_v := by intros; apply ext; exact add_comm _ _
  pent := by intros; apply ext; rfl
  tr := by intros; apply ext; rfl
  tl := by intros; apply ext; rfl

/-- Only a trip to the other object and back contributes a twist. -/
def weight (k : ℤ) : B → B → B → ℤ
  | e, s, e | s, e, s => k
  | _, _, _ => 0

def ops (k : ℤ) : Ops internal where
  i x := ⟨by cases x <;> rfl, 0⟩
  c x y z := ⟨by cases x <;> cases y <;> cases z <;> rfl, weight k x y z⟩

theorem good (k : ℤ) : Compatible regular (ops k) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply ext
    cases x <;> cases y <;> rfl
  · intro x y
    apply ext
    cases x <;> cases y <;> rfl
  · intro x y z t
    apply ext
    change weight k y z t + weight k x y t = 0 + (weight k x y z + weight k x z t)
    cases x <;> cases y <;> cases z <;> cases t <;> simp [weight]
  · intro x
    apply ext
    rfl
  · intro x y z f g
    obtain rfl := f.eq
    obtain rfl := g.eq
    apply ext
    change 0 + ((0 + g.val + (0 + f.val)) + weight k x x x) = 0 + (f.val + g.val)
    cases x <;> simp [weight, add_comm]
  · intro x y z g
    obtain rfl := g.eq
    apply ext
    change 0 + ((0 + g.val) + weight k x y y) = g.val
    cases x <;> cases y <;> simp [weight]
  · intro x y z f
    obtain rfl := f.eq
    apply ext
    change 0 + ((0 + f.val) + weight k x x z) = f.val
    cases x <;> cases z <;> simp [weight]
end Twist

open Twist Twist.B in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452511_c2.main) := by
  intro claim
  have he := (claim internal closed action internal regular).unique (good 0) (good 1)
  have bad : (0 : ℤ) = 1 := congrArg (fun E : Ops internal => Arr.val (E.c e s e)) he
  exact zero_ne_one bad
