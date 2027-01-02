-- corrects: mo-472288
import Mathlib

/-!
# Weil 限制的识别与态射的 Galois 上升

采用整的、分离的有限型域上概形作为簇。候选投影无需预先满足任何泛性质。
几何判据要求它和它的 Galois 共轭构成乘积投影族。态射判据只比较
同一投影的核对上的两条复合，不需给出待上升的态射。
-/
namespace OMA.S_mo_472288_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

abbrev pt (k : Type) [Field k] := Spec (CommRingCat.of k)

def Variety {B : Scheme.{0}} (X : Over B) : Prop :=
  IsIntegral X.left ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

structure Candidate {B E : Scheme.{0}} (p : E ⟶ B) (X : Over B) where
  Y : Over E
  variety : Variety Y
  q : pullback X.hom p ⟶ Y.left
  comm : q ≫ Y.hom = pullback.snd _ _

variable {B E : Scheme.{0}} {p : E ⟶ B} {X Z : Over B}

/-- 由投影 q 诱导的 X(T) → Y(T ×_K L) 在每个测试概形上都是双射。 -/
def RepresentsAt (D : Candidate p X) {T : Scheme.{0}} (t : T ⟶ B) : Prop :=
  ∀ y : pullback t p ⟶ D.Y.left, y ≫ D.Y.hom = pullback.snd _ _ →
    ∃! x : T ⟶ X.left, ∃ h : x ≫ X.hom = t,
      pullback.lift (pullback.fst t p ≫ x) (pullback.snd t p)
        (by rw [Category.assoc, h, pullback.condition]) ≫ D.q = y

def Weil (D : Candidate p X) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ B), RepresentsAt D t

def change (p : E ⟶ B) (f : X ⟶ Z) : pullback X.hom p ⟶ pullback Z.hom p :=
  pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w, pullback.condition])

/-- 在两端的 Weil 表示下，f 是某个 L-态射的限制，当且仅当余单位方块交换。 -/
def Induced (D : Candidate p X) (F : Candidate p Z) (f : X ⟶ Z) : Prop :=
  ∃ g : D.Y ⟶ F.Y, D.q ≫ g.left = change p f ≫ F.q

def FiberTest (D : Candidate p X) (F : Candidate p Z) (f : X ⟶ Z) : Prop :=
  pullback.fst D.q D.q ≫ change p f ≫ F.q =
    pullback.snd D.q D.q ≫ change p f ≫ F.q

variable (K L : Type) [Field K] [Field L] [Algebra K L]

def base : pt L ⟶ pt K := Spec.map (CommRingCat.ofHom (algebraMap K L))

def twist (σ : L ≃ₐ[K] L) : pt L ⟶ pt L :=
  Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

variable {K L}

/-- 基变换后的 X 与按 σ 共轭的 Y，均视为 L-概形。 -/
abbrev extended {A : Over (pt K)} (_D : Candidate (base K L) A) :=
  Over.mk (pullback.snd A.hom (base K L))

def conjugate {A : Over (pt K)} (D : Candidate (base K L) A) (σ : L ≃ₐ[K] L) :=
  Over.mk (D.Y.hom ≫ twist K L σ.symm)

/-- 先在 X_L 的标量因子上施行 Spec σ，再应用同一个候选投影。 -/
def component {A : Over (pt K)} (D : Candidate (base K L) A) (σ : L ≃ₐ[K] L) :
    extended D ⟶ conjugate D σ := by
  have w : twist K L σ ≫ base K L = base K L := by
    unfold twist base
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a
  have e : twist K L σ ≫ twist K L σ.symm = 𝟙 _ := by
    unfold twist
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact σ.apply_symm_apply a
  let u := pullback.snd A.hom (base K L)
  let d : pullback A.hom (base K L) ⟶ pullback A.hom (base K L) :=
    pullback.lift (pullback.fst _ _) (u ≫ twist K L σ)
      (by rw [pullback.condition, Category.assoc, w])
  have hd : d ≫ u = u ≫ twist K L σ := pullback.lift_snd ..
  refine Over.homMk (d ≫ D.q) ?_
  change (d ≫ D.q) ≫ D.Y.hom ≫ twist K L σ.symm = u
  rw [Category.assoc, ← Category.assoc D.q, D.comm, ← Category.assoc, hd,
    Category.assoc, e, Category.comp_id]

/-- 只检验一个 L-概形态射 X_L → ∏_σ Y^σ 是否为同构。
各分量由同一个 q 生成，故分解自动带有要求的 Galois 相容性。 -/
def ProductTest [FiniteDimensional K L] {A : Over (pt K)} (D : Candidate (base K L) A) : Prop :=
  IsIso (Limits.Pi.lift (f := conjugate D) (component D))

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L] (X : Over (pt K)), Variety X →
    ((∃ D : Candidate (base K L) X, Weil D) ↔
      ∃ D : Candidate (base K L) X, ProductTest D) ∧
    (∀ D : Candidate (base K L) X, Weil D ↔ ProductTest D) ∧
    (∀ (Z : Over (pt K)), Variety Z → ∀ (f : X ⟶ Z),
      ((∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D ∧ Weil F ∧ Induced D F f) ↔
       ∃ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        ProductTest D ∧ ProductTest F ∧ FiberTest D F f) ∧
      ∀ (D : Candidate (base K L) X) (F : Candidate (base K L) Z),
        Weil D → Weil F → (Induced D F f ↔ FiberTest D F f)) := by sorry

end
end OMA.S_mo_472288_c2
