-- corrects: mo-34741
import Mathlib

/-!
# 从闭子对象得到内部拓扑

采用初等拓扑斯中幂对象 P = Ω^X 的广义元素语义。
Γ ⟶ P 表示 Γ × X 的子对象，沿 f : Δ ⟶ Γ 预合成即换基。
沿 f 的两个伴随分别取纤维上的并和交，因而覆盖依赖于参数的任意内部指标族。
只列出证明所需的幂对象结构，无需假定外部完备性。
闭族由单态射 i : F ⟶ P 给出。附加条件是闭包算子的固定点对双重否定封闭。
开族是沿伪补取闭族的逆像，在拓扑斯中由拉回表示。
-/

namespace OMA.S_mo_34741_c2

open CategoryTheory

def Stable (H : Type) [HeytingAlgebra H] (S : H → Prop) : Prop :=
  ∀ a, S a → S (aᶜᶜ)

variable {C : Type 1} [Category.{0} C] {P F : C}

def member (i : F ⟶ P) (Γ : C) (a : Γ ⟶ P) : Prop :=
  ∃ b : Γ ⟶ F, b ≫ i = a

variable [∀ Γ : C, HeytingAlgebra (Γ ⟶ P)]

structure Quantifiers (P : C) [∀ Γ : C, HeytingAlgebra (Γ ⟶ P)] where
  union : ∀ {Δ Γ : C}, (Δ ⟶ Γ) → (Δ ⟶ P) → (Γ ⟶ P)
  inter : ∀ {Δ Γ : C}, (Δ ⟶ Γ) → (Δ ⟶ P) → (Γ ⟶ P)
  leftAdj : ∀ {Δ Γ : C} (f : Δ ⟶ Γ), GaloisConnection (union f) (fun a => f ≫ a)
  rightAdj : ∀ {Δ Γ : C} (f : Δ ⟶ Γ), GaloisConnection (fun a => f ≫ a) (inter f)
  neg : ∀ {Δ Γ : C} (f : Δ ⟶ Γ) (a : Γ ⟶ P), f ≫ aᶜ = (f ≫ a)ᶜ

def ClosedFamily (q : Quantifiers P) (i : F ⟶ P) : Prop :=
  (∀ Γ, member i Γ ⊥) ∧ (∀ Γ, member i Γ ⊤) ∧
  (∀ Γ a b, member i Γ a → member i Γ b → member i Γ (a ⊔ b)) ∧
  (∀ {Δ Γ : C} (f : Δ ⟶ Γ) a, member i Δ a → member i Γ (q.inter f a))

def InternalTopology (q : Quantifiers P) (U : ∀ Γ : C, (Γ ⟶ P) → Prop) : Prop :=
  (∀ {Δ Γ : C} (f : Δ ⟶ Γ) a, U Γ a → U Δ (f ≫ a)) ∧
  (∀ Γ, U Γ ⊥) ∧ (∀ Γ, U Γ ⊤) ∧
  (∀ Γ a b, U Γ a → U Γ b → U Γ (a ⊓ b)) ∧
  (∀ {Δ Γ : C} (f : Δ ⟶ Γ) a, U Δ a → U Γ (q.union f a))

theorem main :
    (∀ (X : Type) (S : Set X → Prop), Stable (Set X) S) ∧
    (∀ (C : Type 1) [Category.{0} C] (P F : C) [∀ Γ : C, HeytingAlgebra (Γ ⟶ P)]
      (q : Quantifiers P) (i : F ⟶ P) [Mono i], ClosedFamily q i →
      (∀ Γ, Stable (Γ ⟶ P) (member i Γ)) →
      InternalTopology q (fun Γ a => member i Γ aᶜ)) := by
  sorry

end OMA.S_mo_34741_c2
