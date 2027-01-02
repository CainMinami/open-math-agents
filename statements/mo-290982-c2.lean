-- corrects: mo-290982
import Mathlib

/-!
https://mathoverflow.net/questions/290982
Hyttinen–Kangas, Categoricity and Universal Classes, §§2–3.
https://arxiv.org/abs/1712.08532

论文的闭包定义在最小无量词型的实现集上。这里用所有中间模型的迹描述它，
与原语言和命名基模型后的生成闭包比较。quasi-Urbanik 指稳定子的传递性。
一般比较不需齐性。为解释交换律和有限集的稳定子刻画，另用引理 3.1 的饱和性
所给出的齐性，以及引理 2.35 的生成结论所给出的实现集大小。这里不重证范畴性转移。
二元域向量空间说明不能省去基模型。配对结构说明即使加基也不能随意扩大定义域。
-/

namespace OMA.S_mo_290982_c2

open FirstOrder FirstOrder.Language FirstOrder.Language.Substructure Cardinal
open scoped Cardinal

abbrev ClassOf (L : FirstOrder.Language.{0,0}) := (M : Type) → L.Structure M → Prop

/-- 强子模型关系为子结构。沿嵌入向下封闭，且由有限生成子结构决定。 -/
def Universal {L : FirstOrder.Language.{0,0}} (K : ClassOf L) : Prop :=
  (∀ {M N : Type} [s : L.Structure M] [t : L.Structure N],
    K N t → (M ↪[L] N) → K M s) ∧
  (∀ (M : Type) [s : L.Structure M],
    (∀ Y : Set M, Y.Finite → K (closure L Y) inferInstance) → K M s)

def HKClass {L : FirstOrder.Language.{0,0}} (K : ClassOf L) (μ κ : Cardinal.{0}) : Prop :=
  Universal K ∧ μ = max ℵ₀ L.card ∧ κ.IsRegular ∧ Order.succ μ < κ ∧
  (∀ θ : Cardinal.{0}, ∃ (M : Type) (s : L.Structure M), K M s ∧ θ ≤ #M) ∧
  (∀ (M N : Type) [s : L.Structure M] [t : L.Structure N],
    K M s → K N t → #M = κ → #N = κ → Nonempty (M ≃[L] N))

def StarModel {L : FirstOrder.Language.{0,0}} (K : ClassOf L) (μ κ : Cardinal.{0})
    (M : Type) [s : L.Structure M] : Prop :=
  K M s ∧ μ < #M ∧ ∃ (N : Type) (t : L.Structure N),
    K N t ∧ κ ≤ #N ∧ Nonempty (M ↪[L] N)

variable {L : FirstOrder.Language.{0,0}} {B : Type} [L.Structure B]

def qftp {I : Type} (i : I → B) (x : B) : Set (L.Formula (Option I)) :=
  {φ | φ.IsQF ∧ φ.Realize (fun j => j.elim x i)}

def Locus (A : L.Substructure B) (p : Set (L.Formula (Option A))) : Set B :=
  {x | qftp (L := L) (fun a : A => a.val) x = p}

/-- 定义 2.27。基模型在扩张中的副本用嵌入表示。 -/
def MinimalType (K : ClassOf L) (μ κ : Cardinal.{0}) (A : L.Substructure B)
    (p : Set (L.Formula (Option A))) : Prop :=
  (∃ (N : Type) (_ : L.Structure N), StarModel K μ κ N ∧
    ∃ (i : A ↪[L] N) (x : N), x ∉ Set.range i ∧ qftp (L := L) i x = p) ∧
  ∀ (N : Type) [L.Structure N], StarModel K μ κ N → ∀ (i : A ↪[L] N)
    (D : L.Substructure N), (∀ a, i a ∈ D) → ∀ x y : N, x ∉ D → y ∉ D →
    qftp (L := L) i x = p → qftp (L := L) i y = p →
    qftp (L := L) (fun d : D => d.val) x = qftp (L := L) (fun d : D => d.val) y

def Homogeneous (L : FirstOrder.Language.{0,0}) (B : Type) [L.Structure B] : Prop :=
  ∀ D : L.Substructure B, #D < #B → ∀ x y : B,
    qftp (L := L) (fun d : D => d.val) x = qftp (L := L) (fun d : D => d.val) y →
    ∃ g : B ≃[L] B, (∀ z ∈ D, g z = z) ∧ g x = y

def HK (A : L.Substructure B) (X Y : Set B) : Set B :=
  X ∩ (closure L ((A : Set B) ∪ Y) : Set B)

def OverBase (A : L.Substructure B) : Set (B → B) :=
  {f | ∃ g : B ≃[L] B, (∀ z ∈ A, g z = z) ∧ f = ⇑g}

def Fixed (X : Set B) (G : Set (B → B)) (Y : Set B) : Set B :=
  {x | x ∈ X ∧ ∀ g ∈ G, (∀ z ∈ Y, g z = z) → g x = x}

/-- 只看群在 X 上的作用。定义 3.3–3.4 中 [Y] 是逐点稳定子的公共不动点。 -/
def UrbanikGeometry (X : Set B) (G : Set (B → B)) (c : Set B → Set B) : Prop :=
  (∀ g ∈ G, Set.BijOn g X X) ∧
  (∀ Y ⊆ X, Y.Finite → Fixed X G Y = c Y ∧
    ∀ x ∈ X \ Fixed X G Y, ∀ y ∈ X \ Fixed X G Y,
      ∃ g ∈ G, (∀ z ∈ Y, g z = z) ∧ g x = y) ∧
  (∀ Y ⊆ X, ∀ a ∈ X, ∀ b ∈ X, a ∈ c (insert b Y) → a ∉ c Y → b ∈ c (insert a Y))

/-- 向量空间用模语言表示。子结构是子空间，同构是线性等价。
在每个中间子空间外的传递性给出非代数型延拓的唯一性。 -/
abbrev F := ZMod 2

def LinearAction {V : Type} [AddCommGroup V] [Module F V] (A : Submodule F V) :
    Set (V → V) :=
  {f | ∃ g : V ≃ₗ[F] V, (∀ z ∈ A, g z = z) ∧ f = ⇑g}

def VectorCase : Prop :=
  (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V),
    #V = κ) ∧
  (∀ (V W : Type) [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W],
    ℵ₀ ≤ #V → #V = #W → Nonempty (V ≃ₗ[F] W)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module F V] (D : Submodule F V),
    ∀ x y : V, x ∉ D → y ∉ D → ∃ g ∈ LinearAction D, g x = y) ∧
  (∀ (V : Type) [AddCommGroup V] [Module F V] (A : Submodule F V), A ≠ ⊥ → A ≠ ⊤ →
    let X := (A : Set V)ᶜ
    let c := fun Y : Set V => X ∩ (Submodule.span F ((A : Set V) ∪ Y) : Set V)
    UrbanikGeometry X (LinearAction A) c ∧
    ∀ b ∈ X, (X ∩ (Submodule.span F {b} : Set V)) ⊂ c {b})

/-- 在同一范畴模型中，整个模型上即使加基也可能没有交换律，
而最小型上的闭包是具有遗传传递性的离散几何。 -/
def AmbientFailure : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsRegular → Order.succ ℵ₀ < κ →
    ∃ (L : FirstOrder.Language.{0,0}) (K : ClassOf L), HKClass K ℵ₀ κ ∧
    ∃ (B : Type) (_ : L.Structure B), StarModel K ℵ₀ κ B ∧ #B = κ ∧
    ∃ A : L.Substructure B, #A = Order.succ ℵ₀ ∧
    ∃ p : Set (L.Formula (Option A)), MinimalType K ℵ₀ κ A p ∧
      let X := Locus A p
      UrbanikGeometry X (OverBase A) (HK A X) ∧ (∀ Y ⊆ X, HK A X Y = Y) ∧
      ∃ a ∈ X, ∃ b ∉ X, a ∈ closure L (insert b (A : Set B)) ∧
        a ∉ closure L (A : Set B) ∧ b ∉ closure L (insert a (A : Set B))

theorem main :
    (∀ (L : FirstOrder.Language.{0,0}) (K : ClassOf L) (μ κ : Cardinal.{0}), HKClass K μ κ →
      ∀ (B : Type) [L.Structure B], StarModel K μ κ B →
      ∀ (A : L.Substructure B), #A = Order.succ μ → #A < #B →
      ∀ p : Set (L.Formula (Option A)), MinimalType K μ κ A p →
      let X := Locus A p
      (∀ Y ⊆ X,
        HK A X Y = X ∩ (closure L[[(A : Set B)]] Y : Set B) ∧
        X ∩ (closure L Y : Set B) ⊆ HK A X Y ∧
        IsLeast {Z : Set B | Y ⊆ Z ∧ ∃ D : L.Substructure B,
          StarModel K μ κ D ∧ A ≤ D ∧ Z = X ∩ (D : Set B)} (HK A X Y) ∧
        (HK A X Y = Y ↔ ∃ D : L.Substructure B,
          StarModel K μ κ D ∧ A ≤ D ∧ Y = X ∩ (D : Set B)) ∧
        (∀ x, x ∈ HK A X Y ↔ ∃ T ⊆ Y, T.Finite ∧ x ∈ HK A X T)) ∧
      (Homogeneous L B → #A < #X → UrbanikGeometry X (OverBase A) (HK A X))) ∧
    VectorCase ∧ AmbientFailure := by
  sorry

end OMA.S_mo_290982_c2
