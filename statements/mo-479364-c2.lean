-- corrects: mo-479364
import Mathlib

/-!
MathOverflow 479364, https://mathoverflow.net/questions/479364

分别考察原题的普通局部环和单位元处完备化。用点函子描述代数群，群律用加法记号，
不要求交换。形式群用其在带增广的幂零加厚上的点函子描述，态射是自然群同态。
结论对包含加法群的任何满子范畴都成立，包括全部代数群和满足 Hilbert 90
的代数群。目标也可以限制到形式完备化的本质像。
-/

namespace OMA.S_mo_479364_c2

open CategoryTheory

variable {k : Type} [Field k]

abbrev GroupsOver (k : Type) [Field k] := CommAlgCat.{0} k ⥤ AddGrpCat.{0}

/-- 加法代数群的点函子。 -/
def ga (k : Type) [Field k] : GroupsOver k where
  obj R := AddGrpCat.of R
  map f := AddGrpCat.ofHom f.hom.toAddMonoidHom
  map_id _ := by apply AddGrpCat.ext; intro; rfl
  map_comp _ _ := by apply AddGrpCat.ext; intro; rfl

/-- 有限型交换代数表示的群函子，即仿射代数群。 -/
def AffineAlgebraic (G : GroupsOver k) : Prop :=
  ∃ A : CommAlgCat.{0} k, Algebra.FiniteType k A ∧
    ∃ e : ∀ R : CommAlgCat.{0} k, G.obj R ≃ (A →ₐ[k] R),
      ∀ {R S : CommAlgCat.{0} k} (f : R ⟶ S) (x : G.obj R),
        e S (G.map f x) = f.hom.comp (e R x)

/-- 非交换连续 H¹ 消失的有限 Galois 扩张表述。对代数群，连续余循环
在某个有限 Galois 层上定义，而使它成为余边界的点也由该层的核固定。 -/
def Hilbert90 (G : GroupsOver k) : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
    let act := fun σ : L ≃ₐ[K] L =>
      G.map (CommAlgCat.ofHom (σ.toAlgHom.restrictScalars k))
    ∀ c : (L ≃ₐ[K] L) → G.obj (CommAlgCat.of k L),
      (∀ σ τ, c (σ * τ) = c σ + act σ (c τ)) →
      ∃ b : G.obj (CommAlgCat.of k L), ∀ σ, c σ + act σ b = b

/-- 对仿射代数群，这是单位元处局部环的 R 点。由 Yoneda 引理，下面的
自然函数正是坐标环元素，此条件恰好要求点能延拓到局部化。 -/
def germ (G : GroupsOver k) (R : CommAlgCat.{0} k) : Set (G.obj R) :=
  {x | ∀ u : ∀ S : CommAlgCat.{0} k, G.obj S → S,
    (∀ {S T : CommAlgCat.{0} k} (f : S ⟶ T) (y : G.obj S),
      u T (G.map f y) = f.hom (u S y)) →
    u (CommAlgCat.of k k) 0 ≠ 0 → IsUnit (u R x)}

/-- 普通张量积上的局部 Hopf 余乘法若与原群律相容，局部环的点函子
就会成为原群函子的子群函子。 -/
def HasLocalLaw (G : GroupsOver k) : Prop :=
  ∃ (L : GroupsOver k) (j : L ⟶ G), ∀ R,
    Function.Injective (j.app R) ∧ Set.range (j.app R) = germ G R

/-- 增广理想中的每个元素都幂零，特别包括所有剩余域为 k 的局部 Artin 测试代数。 -/
def infinitesimal (k : Type) [Field k] :
    ObjectProperty (Over (CommAlgCat.of k k)) :=
  fun A => ∀ x : A.left, A.hom.hom x = 0 → IsNilpotent x

abbrev Test (k : Type) [Field k] := (infinitesimal k).FullSubcategory

def points (G : GroupsOver k) (A : Test k) : AddSubgroup (G.obj A.obj.left) :=
  (G.map A.obj.hom).hom.ker

def formalGroup (G : GroupsOver k) : Test k ⥤ AddGrpCat.{0} where
  obj A := AddGrpCat.of (points G A)
  map {A B} f := AddGrpCat.ofHom
    { toFun := fun x => ⟨G.map f.hom.left x.val, by
        change (G.map f.hom.left ≫ G.map B.obj.hom) x.val = 0
        rw [← G.map_comp, Over.w]
        exact x.property⟩
      map_zero' := Subtype.ext (map_zero (G.map f.hom.left).hom)
      map_add' := fun x y => Subtype.ext (map_add (G.map f.hom.left).hom x.val y.val) }
  map_id A := by
    apply AddGrpCat.ext
    intro x
    apply Subtype.ext
    change G.map (𝟙 A.obj.left) x.val = x.val
    rw [G.map_id]
    rfl
  map_comp f g := by
    apply AddGrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (G.map_comp f.hom.left g.hom.left) x.val

def formalMap {G H : GroupsOver k} (η : G ⟶ H) : formalGroup G ⟶ formalGroup H where
  app A := AddGrpCat.ofHom
    { toFun := fun x => ⟨η.app A.obj.left x.val, by
        change (η.app A.obj.left ≫ H.map A.obj.hom) x.val = 0
        rw [← η.naturality]
        change (η.app _).hom ((G.map A.obj.hom).hom x.val) = 0
        rw [show (G.map A.obj.hom).hom x.val = 0 from x.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero (η.app A.obj.left).hom)
      map_add' := fun x y => Subtype.ext (map_add (η.app A.obj.left).hom x.val y.val) }
  naturality A B f := by
    apply AddGrpCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (η.naturality f.hom.left) x.val

/-- 单位元处的形式完备化函子，在增广代数上取约化到单位元的点。 -/
def completion (k : Type) [Field k] : GroupsOver k ⥤ (Test k ⥤ AddGrpCat.{0}) where
  obj := formalGroup
  map := formalMap
  map_id _ := by apply NatTrans.ext; funext A; apply AddGrpCat.ext; intro x; rfl
  map_comp _ _ := by apply NatTrans.ext; funext A; apply AddGrpCat.ext; intro x; rfl

/-- 即使满足 Hilbert 90，加法群的普通局部环也不能继承原群律。
在任何包含加法群的满子范畴上，完备化不反映同构，且不存在与完备化
复合后自然同构于恒等函子的左伪逆，因而也没有双边伪逆。 -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    AffineAlgebraic (ga (ZMod p)) ∧ Hilbert90 (ga (ZMod p)) ∧
    ¬ HasLocalLaw (ga (ZMod p)) ∧
    ∀ (P : ObjectProperty (GroupsOver (ZMod p))), P (ga (ZMod p)) →
      let F := P.ι ⋙ completion (ZMod p)
      ¬ F.ReflectsIsomorphisms ∧
        ∀ (Q : ObjectProperty (Test (ZMod p) ⥤ AddGrpCat.{0}))
          (h : ∀ X, Q (F.obj X)),
          ¬ ∃ R : Q.FullSubcategory ⥤ P.FullSubcategory,
            Nonempty (Q.lift F h ⋙ R ≅ 𝟭 P.FullSubcategory) := by sorry

end OMA.S_mo_479364_c2
