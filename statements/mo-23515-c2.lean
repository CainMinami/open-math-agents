-- corrects: mo-23515
import Mathlib

/-!
# 严格共尾的 Waldhausen 子范畴诱导的 K 理论映射

原题 https://mathoverflow.net/questions/23515/cofinal-inclusions-of-waldhausen-categories
原帖作者 Inna 在末段问，不要求子范畴为满子范畴时能对 K(B) → K(C) 说些什么。

沿用 @evnsnclr 在 mo-23515 中给出的 Waldhausen 公理与 S 构造的对角神经。
范畴取小范畴，在 S 构造的对角线上固定零对象，C 中取 F(0)。包含在对象上单射
且忠实，保留零对象、余纤维化、弱等价及沿余纤维化的推出，反映弱等价，也反映
余纤维仍在子范畴中的余纤维化。

对于 K(B) → K(C) 的连通分支，结论给出一个商群描述。严格共尾保证满射。
在扩张封闭的条件下，核恰由 C 中仅涉及 B 的对象的弱等价关系和余纤维序列
关系生成。特别地，满包含在 K₀ 上给出同构。

K₀ 采用标准的 Waldhausen 表示（Weibel, The K-book, II.9.1.2）。证明对
任意群值的边标号验证基本群的泛性质，将此表示与 π₁(wS) 联系起来，并证明
包含诱导的映射在这一对应下相容。

在去环化空间 wS 上，映射是单纯单射。将来自 B 的图逐维压成一点得到的相对
单纯集只有一个顶点，边路基本群平凡。Lean 同时验证了实现后的推出正方形。
按单纯单射的几何实现是 CW 子复形包含这一标准事实，这个商给出去环化映射
的同伦余纤维模型。这里不主张非满包含在所有高阶 K 群上给出同构。
-/

namespace OMA.S_mo_23515_c2

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

structure Waldhausen (C : Type) [SmallCategory C] where
  zero : C
  isZero : IsZero zero
  cof : MorphismProperty C
  we : MorphismProperty C
  cof_iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → cof f
  we_iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → we f
  cof_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), cof f → cof g → cof (f ≫ g)
  we_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), we f → we g → we (f ≫ g)
  cof_from_zero : ∀ X : C, cof (isZero.to_ X)
  pushout_exists : ∀ {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y),
    cof f → HasPushout f g
  cobase_change : ∀ {A X Y P : C} {f : A ⟶ X} {g : A ⟶ Y}
    {l : X ⟶ P} {r : Y ⟶ P}, cof f → IsPushout f g l r → cof r
  gluing : ∀ {A X Y P A' X' Y' P' : C}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {l' : X' ⟶ P'} {r' : Y' ⟶ P'}
    (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (p : P ⟶ P'),
    cof f → cof f' → IsPushout f g l r → IsPushout f' g' l' r' →
    f ≫ x = a ≫ f' → g ≫ y = a ≫ g' → l ≫ p = x ≫ l' → r ≫ p = y ≫ r' →
    we a → we x → we y → we p

variable {B : Type} {C : Type} [SmallCategory B] [SmallCategory C]

structure Exact (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) : Prop where
  zero : ∀ {X : B}, IsZero X → IsZero (F.obj X)
  cof : ∀ {X Y : B} {f : X ⟶ Y}, b.cof f → c.cof (F.map f)
  we : ∀ {X Y : B} {f : X ⟶ Y}, b.we f → c.we (F.map f)
  pushout : ∀ {A X Y P : B} {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P},
    b.cof f → IsPushout f g l r → IsPushout (F.map f) (F.map g) (F.map l) (F.map r)

def CofiberIn (c : Waldhausen C) (F : B ⥤ C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Q : B) (q : Y ⟶ F.obj Q),
    IsPushout f (c.isZero.from_ X) q (c.isZero.to_ (F.obj Q))

structure WaldhausenInclusion (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) : Prop
    extends Exact b c F where
  obj_injective : Function.Injective F.obj
  faithful : F.Faithful
  reflects_we : ∀ {X Y : B} {f : X ⟶ Y}, c.we (F.map f) → b.we f
  cof_of_cofiber : ∀ {X Y : B} {f : X ⟶ Y},
    c.cof (F.map f) → CofiberIn c F (F.map f) → b.cof f

def ExtensionClosed (c : Waldhausen C) (F : B ⥤ C) : Prop :=
  ∀ {A Q : B} {X : C} (i : F.obj A ⟶ X) (q : X ⟶ F.obj Q),
    c.cof i → IsPushout i (c.isZero.from_ (F.obj A)) q (c.isZero.to_ (F.obj Q)) →
    ∃ X' : B, F.obj X' = X

def StrictlyCofinal (F : B ⥤ C) : Prop :=
  ∀ X : C, ∃ (Y Z : B) (l : X ⟶ F.obj Z) (r : F.obj Y ⟶ F.obj Z),
    Nonempty (IsColimit (BinaryCofan.mk l r))

abbrev Ordinal (n : SimplexCategory) := Fin (n.len + 1)

/-- 第一坐标记录子商，第二坐标记录逐对象弱等价链。 -/
abbrev DiagramIndex (n : SimplexCategory) := Arrow (Ordinal n) × Ordinal n

def interval {n : SimplexCategory} {i j : Ordinal n} (h : i ≤ j) : Arrow (Ordinal n) :=
  Arrow.mk (homOfLE h)

def atInterval {n : SimplexCategory} {i j : Ordinal n} (h : i ≤ j) (s : Ordinal n) :
    DiagramIndex n := (interval h, s)

def step {n : SimplexCategory} {i j k l s t : Ordinal n} {hij : i ≤ j} {hkl : k ≤ l}
    (hik : i ≤ k) (hjl : j ≤ l) (hst : s ≤ t) :
    atInterval hij s ⟶ atInterval hkl t :=
  ⟨Arrow.homMk (homOfLE hik) (homOfLE hjl) (Subsingleton.elim _ _), homOfLE hst⟩

structure IsWaldhausenDiagram (c : Waldhausen C) (z : C) {n : SimplexCategory}
    (A : DiagramIndex n ⥤ C) : Prop where
  zero : ∀ (i s : Ordinal n), A.obj (atInterval (le_refl i) s) = z
  cof : ∀ {i j k s : Ordinal n} (hij : i ≤ j) (hjk : j ≤ k),
    c.cof (A.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
  quotient : ∀ {i j k s : Ordinal n} (hij : i ≤ j) (hjk : j ≤ k),
    IsPushout
      (A.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
      (A.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
      (A.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
      (A.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s)))
  vertical : ∀ {i j s t : Ordinal n} (hij : i ≤ j) (hst : s ≤ t),
    c.we (A.map (step (hij := hij) (hkl := hij) le_rfl le_rfl hst))

def ordinalMap {m n : SimplexCategory} (f : m ⟶ n) : Ordinal m ⥤ Ordinal n where
  obj := f.toOrderHom
  map g := homOfLE (f.toOrderHom.monotone (leOfHom g))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def diagramIndexMap {m n : SimplexCategory} (f : m ⟶ n) : DiagramIndex m ⥤ DiagramIndex n :=
  (ordinalMap f).mapArrow.prod (ordinalMap f)

abbrev restrictDiagram {c : Waldhausen C} {z : C} {m n : SimplexCategory}
    {A : DiagramIndex n ⥤ C} (h : IsWaldhausenDiagram c z A) (f : m ⟶ n) :
    IsWaldhausenDiagram c z (diagramIndexMap f ⋙ A) where
  zero i s := h.zero (f.toOrderHom i) (f.toOrderHom s)
  cof hij hjk := h.cof (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk)
  quotient hij hjk := h.quotient (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk)
  vertical hij hst := h.vertical (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hst)

/-- z 取指定的零对象。对包含函子，在目标中选用源零对象的像。 -/
def wS (c : Waldhausen C) (z : C) : SSet.{0} where
  obj n := {A : DiagramIndex n.unop ⥤ C // IsWaldhausenDiagram c z A}
  map f := ↾fun A ↦ ⟨diagramIndexMap f.unop ⋙ A.val, restrictDiagram A.property f.unop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def wSMap {b : Waldhausen B} {c : Waldhausen C} {F : B ⥤ C}
    (e : Exact b c F) : wS b b.zero ⟶ wS c (F.obj b.zero) where
  app _ := ↾fun A ↦ ⟨A.val ⋙ F,
    { zero := fun i s ↦ congrArg F.obj (A.property.zero i s)
      cof := fun hij hjk ↦ e.cof (A.property.cof hij hjk)
      quotient := fun hij hjk ↦
        e.pushout (A.property.cof hij hjk) (A.property.quotient hij hjk)
      vertical := fun hij hst ↦ e.we (A.property.vertical hij hst) }⟩
  naturality _ _ _ := rfl

/-- 对约化单纯集，这是边路基本群的三角形关系。靶群无需交换。 -/
def EdgeLaw (X : SSet.{0}) {G : Type} [AddGroup G] (w : X _⦋1⦌ → G) : Prop :=
  ∀ t : X _⦋2⦌, w (X.δ 1 t) = w (X.δ 2 t) + w (X.δ 0 t)

/-- 相对单纯集的每一维都恰好压掉来自子范畴的图。 -/
def RelativeModel {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  Mono f ∧ ∃ (R : SSet.{0}) (q : Y ⟶ R) (p : (⊤_ SSet.{0}) ⟶ R),
    IsPushout f (terminal.from X) q p ∧
    IsPushout (SSet.toTop.map f) (SSet.toTop.map (terminal.from X))
      (SSet.toTop.map q) (SSet.toTop.map p) ∧
    Nonempty (R _⦋0⦌) ∧ Subsingleton (R _⦋0⦌) ∧
    (∀ (G : Type) [AddGroup G] (w : R _⦋1⦌ → G), EdgeLaw R w → ∀ a, w a = 0) ∧
    ∀ n, Function.Surjective (q.app n) ∧
      ∀ x y, q.app n x = q.app n y ↔
        x = y ∨ (x ∈ Set.range (f.app n) ∧ y ∈ Set.range (f.app n))

def Sequence (c : Waldhausen C) (A X Q : C) : Prop :=
  ∃ (i : A ⟶ X) (q : X ⟶ Q), c.cof i ∧
    IsPushout i (c.isZero.from_ A) q (c.isZero.to_ Q)

/-- 用指定对象族在环境范畴中的所有弱等价和余纤维序列列出关系。 -/
def relations {I G : Type} [AddCommGroup G] (c : Waldhausen C)
    (D : I → C) (v : I → G) : Set G :=
  {z | (∃ (X Y : I) (f : D X ⟶ D Y), c.we f ∧ z = v X - v Y) ∨
       (∃ A X Q : I, Sequence c (D A) (D X) (D Q) ∧ z = v X - (v A + v Q))}

def relSub (c : Waldhausen C) : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure (relations c id FreeAbelianGroup.of)

abbrev K₀ (c : Waldhausen C) := FreeAbelianGroup C ⧸ relSub c

def objClass (c : Waldhausen C) (X : C) : K₀ c :=
  QuotientAddGroup.mk' (relSub c) (FreeAbelianGroup.of X)

/-- 边标号给出基本群的泛性质。唯一顶点和退化边关系也包含在内。 -/
def PresentsLoops (X : SSet.{0}) {H : Type} [AddGroup H] (v : X _⦋1⦌ → H) : Prop :=
  Nonempty (X _⦋0⦌) ∧ Subsingleton (X _⦋0⦌) ∧ EdgeLaw X v ∧
  ∀ (G : Type) [AddGroup G] (w : X _⦋1⦌ → G), EdgeLaw X w →
    ∃! g : H →+ G, ∀ a, g (v a) = w a

def label (c : Waldhausen C) (z : C) (a : (wS c z) _⦋1⦌) : K₀ c :=
  objClass c (a.val.obj (atInterval (n := ⦋1⦌) (i := 0) (j := 1) (by decide) 0))

theorem main : ∀ {B C : Type} [SmallCategory B] [SmallCategory C]
    (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) (inc : WaldhausenInclusion b c F),
    ExtensionClosed c F → StrictlyCofinal F →
    RelativeModel (wSMap inc.toExact) ∧
    PresentsLoops (wS b b.zero) (label b b.zero) ∧
    PresentsLoops (wS c (F.obj b.zero)) (label c (F.obj b.zero)) ∧
    ∃ φ : K₀ b →+ K₀ c, (∀ X, φ (objClass b X) = objClass c (F.obj X)) ∧
      (∀ a, φ (label b b.zero a) =
        label c (F.obj b.zero) ((wSMap inc.toExact).app _ a)) ∧
      Function.Surjective φ ∧
      φ.ker = AddSubgroup.closure (relations c F.obj (objClass b)) ∧
      (F.Full → Function.Bijective φ) := by sorry

end OMA.S_mo_23515_c2
