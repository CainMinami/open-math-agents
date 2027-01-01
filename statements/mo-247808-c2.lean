-- corrects: mo-247808
import Mathlib

/-!
MathOverflow 247808，Stix 序言第 xiv 页的四问。
有限 étale 覆盖的纤维直接用几何点的提升表示。沿 X̄ → X 拉回后取纤维，
由拉回的泛性质即得 X 上的纤维。此写法使几何路径的像就是自然同构的限制。
-/

namespace OMA.S_mo_247808_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

/-- S 上的有限 étale 覆盖，允许非连通覆盖。 -/
structure FEt (S : Scheme.{0}) where
  Y : Scheme.{0}
  p : Y ⟶ S
  fin : IsFinite p
  et : Etale p

variable {S T : Scheme.{0}}

instance coverCategory (S : Scheme.{0}) : Category (FEt S) where
  Hom V W := { f : V.Y ⟶ W.Y // f ≫ W.p = V.p }
  id V := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.val ≫ g.val, by rw [Category.assoc, g.property, f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- 覆盖的基变换。 -/
def change (f : T ⟶ S) : FEt S ⥤ FEt T where
  obj V := ⟨pullback V.p f, pullback.snd V.p f,
    by have := V.fin; infer_instance, by have := V.et; infer_instance⟩
  map {V W} h := ⟨pullback.lift (pullback.fst V.p f ≫ h.val) (pullback.snd V.p f)
    (by rw [Category.assoc, h.property, pullback.condition]), pullback.lift_snd _ _ _⟩
  map_id V := by
    apply Subtype.ext
    have hi {B : Scheme.{0}} (W : FEt B) : Subtype.val (𝟙 W : W ⟶ W) = 𝟙 W.Y := rfl
    apply pullback.hom_ext <;> simp [hi]
  map_comp h i := by
    apply Subtype.ext
    have hc {B : Scheme.{0}} {U V W : FEt B} (a : U ⟶ V) (b : V ⟶ W) :
        (a ≫ b).val = a.val ≫ b.val := rfl
    apply pullback.hom_ext <;> simp [hc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]

/-- 纤维函子取值于集合，保留提升本身。 -/
def fiber {U : Scheme.{0}} (x : U ⟶ S) : FEt S ⥤ Type where
  obj V := { t : U ⟶ V.Y // t ≫ V.p = x }
  map h := TypeCat.ofHom fun t => ⟨t.val ≫ h.val,
    by rw [Category.assoc, h.property, t.property]⟩
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact Category.comp_id t.val
  map_comp h i := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact (Category.assoc t.val h.val i.val).symm

/-- 固定 k、可分闭包 K 和几何连通的分离有限型 k 概形。 -/
structure Model where
  k : Type
  [fk : Field k]
  K : Type
  [fK : Field K]
  [alg : Algebra k K]
  [sep : IsSepClosure k K]
  X : Scheme.{0}
  p : X ⟶ Spec (.of k)
  ft : LocallyOfFiniteType p
  qc : QuasiCompact p
  separated : IsSeparated p
  connected : GeometricallyConnected p

instance (M : Model) : Field M.k := M.fk
instance (M : Model) : Field M.K := M.fK
instance (M : Model) : Algebra M.k M.K := M.alg

abbrev base (M : Model) : Spec (.of M.K) ⟶ Spec (.of M.k) :=
  Spec.map (CommRingCat.ofHom (algebraMap M.k M.K))

abbrev Xbar (M : Model) := pullback M.p (base M)
abbrev forgetK (M : Model) : Xbar M ⟶ M.X := pullback.fst _ _
abbrev overK (M : Model) : Xbar M ⟶ Spec (.of M.K) := pullback.snd _ _
abbrev GalK (M : Model) := M.K ≃ₐ[M.k] M.K

/-- 允许取值于任意可分闭域的几何点。 -/
structure Point (M : Model) where
  Ω : Type
  [fld : Field Ω]
  [closed : IsSepClosed Ω]
  pt : Spec (.of Ω) ⟶ Xbar M

variable {M : Model}

instance (x : Point M) : Field x.Ω := x.fld

structure Rational (M : Model) where
  a : Spec (.of M.k) ⟶ M.X
  comm : a ≫ M.p = 𝟙 _

def abar (a : Rational M) : Point M where
  Ω := M.K
  fld := M.fK
  closed := M.sep.sep_closed
  pt := pullback.lift (base M ≫ a.a) (𝟙 _) (by rw [Category.assoc, a.comm]; simp)

abbrev geometric (x : Point M) := fiber x.pt
abbrev arithmetic (x : Point M) := change (forgetK M) ⋙ geometric x
abbrev EtPath (x y : Point M) := geometric x ≅ geometric y
abbrev GeoPi (x : Point M) := Aut (geometric x)
abbrev PiX (x : Point M) := Aut (arithmetic x)

def imagePath {x y : Point M} (γ : EtPath x y) : arithmetic x ≅ arithmetic y :=
  Functor.isoWhiskerLeft (change (forgetK M)) γ

def inclusion (x : Point M) : GeoPi x →* PiX x :=
  (Functor.mapAut (geometric x)
    ((Functor.whiskeringLeft _ _ (Type)).obj (change (forgetK M))))

def conjugate {x y : Point M} (γ : EtPath x y) : PiX x ≃* PiX y :=
  Aut.autMulEquivOfIso (imagePath γ)

abbrev groundCover (M : Model) := FEt (Spec (.of M.k))
abbrev groundFiber (M : Model) := fiber (base M)

def specAut (g : GalK M) : Spec (.of M.K) ⟶ Spec (.of M.K) :=
  Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom)

def galoisAction (g : GalK M) {V : groundCover M} (v : (groundFiber M).obj V) :
    (groundFiber M).obj V :=
  ⟨specAut g ≫ v.val, by
    rw [Category.assoc, v.property]
    unfold specAut base
    rw [← Spec.map_comp]
    have eq : CommRingCat.ofHom (algebraMap M.k M.K) ≫
        CommRingCat.ofHom g.toAlgHom.toRingHom = CommRingCat.ofHom (algebraMap M.k M.K) := by
      ext t
      exact g.commutes t
    rw [eq]⟩

def trivialCover (S : Scheme.{0}) : FEt S := ⟨S, 𝟙 _, inferInstance, inferInstance⟩

/-- V 的每个 K 点在 X̄ 上给出双重拉回覆盖的全局截面。 -/
def constantSection (V : groundCover M) (v : (groundFiber M).obj V) :
    trivialCover (Xbar M) ⟶ (change (forgetK M)).obj ((change M.p).obj V) :=
  let t : Xbar M ⟶ pullback V.p M.p :=
    pullback.lift (overK M ≫ v.val) (forgetK M)
      (by rw [Category.assoc, v.property]; exact (pullback.condition (f := M.p) (g := base M)).symm)
  ⟨pullback.lift t (𝟙 (Xbar M)) (by
    change t ≫ pullback.snd V.p M.p = 𝟙 _ ≫ forgetK M
    rw [Category.id_comp]; exact pullback.lift_snd _ _ _), pullback.lift_snd _ _ _⟩

def basePoint (x : Point M) (V : groundCover M) (v : (groundFiber M).obj V) :
    (arithmetic x).obj ((change M.p).obj V) :=
  (geometric x).map (constantSection V v) ⟨x.pt, Category.comp_id _⟩

/-- 题设的同伦正合列。pr 的含义由它在所有基域覆盖上的作用指定。 -/
structure HomotopySequence (M : Model) where
  pr : ∀ x : Point M, PiX x →* GalK M
  restriction : ∀ (x : Point M) (u : PiX x) (g : GalK M), pr x u = g ↔
    ∀ (V : groundCover M) (v : (groundFiber M).obj V),
      u.hom.app ((change M.p).obj V) (basePoint x V v) = basePoint x V (galoisAction g v)
  injective : ∀ x, Function.Injective (inclusion (M := M) x)
  exactness : ∀ x, (inclusion x).range = (pr x).ker
  surjective : ∀ x, Function.Surjective (pr x)

/-- 用每个有限纤维上的局部常值性表示到基本群的连续性。 -/
def ContinuousOnFibers {x : Point M} (s : GalK M →* PiX x) : Prop :=
  ∀ (V : FEt M.X) (t : (arithmetic x).obj V),
    IsLocallyConstant (fun g => (s g).hom.app V t)

/-- 在有理点处，sₐ 的作用是将覆盖的 K 点与 Spec(g) 复合。 -/
def FromRational (a : Rational M) (s : GalK M →* PiX (abar a)) : Prop :=
  ContinuousOnFibers s ∧
  ∀ (g : GalK M) (V : FEt M.X) (t : (arithmetic (abar a)).obj V),
    ((s g).hom.app V t).val ≫ pullback.fst V.p (forgetK M) =
      specAut g ≫ t.val ≫ pullback.fst V.p (forgetK M)

def IsSplitting (E : HomotopySequence M) {x : Point M} (s : GalK M →* PiX x) : Prop :=
  ContinuousOnFibers s ∧ ∀ g, E.pr x (s g) = g

abbrev Splitting (E : HomotopySequence M) (x : Point M) :=
  { s : GalK M →* PiX x // IsSplitting E s }

def transport {x y : Point M} (γ : EtPath x y) (s : GalK M →* PiX x) :
    GalK M →* PiX y :=
  (conjugate γ).toMonoidHom.comp s

def GeometricConjugate {x : Point M} (s t : GalK M →* PiX x) : Prop :=
  ∃ u : GeoPi x, ∀ g, t g = inclusion x u * s g * (inclusion x u)⁻¹

def Classes (E : HomotopySequence M) (x : Point M) :=
  Quot (fun s t : Splitting E x => GeometricConjugate s.val t.val)

def classOf {E : HomotopySequence M} {x : Point M} (s : Splitting E x) : Classes E x :=
  Quot.mk _ s

/-- 给定同伦正合列。任意两几何点之间存在几何路径。几何路径在基域纤维
上为恒等，故在算术基本群上保持投影。有理点诱导的连续作用给出分裂，
所有路径给出的截面恰好形成几何共轭轨道。最后一项同时指定所有基点
间的典范识别、在代表元上的公式及三基点余循环。 -/
theorem main : ∀ (M : Model) (E : HomotopySequence M),
    (∀ x y : Point M, Nonempty (EtPath x y)) ∧
    (∀ (x y : Point M) (γ : EtPath x y) (V : groundCover M) (v : (groundFiber M).obj V),
      (imagePath γ).hom.app ((change M.p).obj V) (basePoint x V v) = basePoint y V v) ∧
    (∀ (x y : Point M) (γ : EtPath x y) (u : PiX x),
      E.pr y (conjugate γ u) = E.pr x u) ∧
    (∀ a : Rational M, ∃! s : GalK M →* PiX (abar a), FromRational a s) ∧
    (∀ (a : Rational M) (s : GalK M →* PiX (abar a)), FromRational a s →
      IsSplitting E s ∧
      ∀ (x : Point M) (γ : EtPath (abar a) x),
        IsSplitting E (transport γ s) ∧
        ∀ t : GalK M →* PiX x, (∃ δ : EtPath (abar a) x, t = transport δ s) ↔
          GeometricConjugate (transport γ s) t) ∧
    (∀ (x : Point M) (u v : Splitting E x),
      classOf u = classOf v ↔ GeometricConjugate u.val v.val) ∧
    ∃! e : ∀ x y : Point M, Classes E x ≃ Classes E y,
      (∀ (x y : Point M) (γ : EtPath x y) (u : Splitting E x),
        ∃ h : IsSplitting E (transport γ u.val),
          e x y (classOf u) = classOf (E := E) ⟨transport γ u.val, h⟩) ∧
      (∀ x, e x x = Equiv.refl _) ∧
      (∀ x y z, (e x y).trans (e y z) = e x z) := by sorry

end
end OMA.S_mo_247808_c2
