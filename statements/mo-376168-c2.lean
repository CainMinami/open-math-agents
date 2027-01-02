-- corrects: mo-376168
import Mathlib

/-!
# 典范同构与受限单价性
原题 https://mathoverflow.net/questions/376168/canonical-isomorphisms-and-hott

这里给出一种依赖于数学语境的语义答案。采用带表示的类型，一个类型的表示
由原始表达式、合法性条件及表达式间的等价关系组成。典范性采用商的泛性质
中的比较映射判据，即保持每个表达式的定义域和解释。无需指定哪些双射可用。
这是一种明确的典范性约定，并不声称涵盖数学家使用该词的所有方式。

在 Lean 的依赖类型论中构造一个 Tarski 宇宙。上下文中的类型为取值于该宇宙
的族，项为解码后族的截面，代换为预合成。Π、Σ、Id 按逐点给出的等价解释，
其正逆函数给出相应的编码和解码。宇宙的命题相等到典范同构的标准映射是
双射。对典范同构可作带反身计算律的依赖消去。相等也成立于解码后的
Lean 类型，沿此相等的代换逐点实现给定同构，包括在任意上下文中。
这里不改变 Lean 的判断相等，也不把未附表示的任意 Lean 类型相等当作宇宙路径。

最后一项检验原题所引 Buzzard 的局部化问题。对同一基环上的任意两个局部化，
使用全部可逆分母作分式表示。宇宙中的相等恰好实现 R-代数同构，允许不同
的局部化子幺半群和不同的实现，也无需基环是整环。
相关工作包括 Sattler 与 Vezzosi 的 Partial Univalence in n-truncated Type Theory
以及 Contente 与 Maietti 的 The compatibility of the minimalist foundation with
homotopy type theory。这里的表示判据和模型独立给出。
-/

namespace OMA.S_mo_376168_c2

structure Ty where
  Expr : Type
  valid : Expr → Prop
  rel : Setoid {x // valid x}

def El (A : Ty) : Type := Quotient A.rel

def denote (A : Ty) (x : {a // A.valid a}) : El A := Quotient.mk A.rel x

def Canonical (A B : Ty) (e : El A ≃ El B) : Prop :=
  ∃ h : A.Expr = B.Expr,
    (∀ a, A.valid a ↔ B.valid (cast h a)) ∧
    ∀ a b, cast h a.val = b.val → e (denote A a) = denote B b

def idToCanonical (A B : Ty) (p : PLift (A = B)) :
    {e : El A ≃ El B // Canonical A B e} :=
  ⟨Equiv.cast (congrArg El p.down), by
    obtain ⟨rfl⟩ := p
    exact ⟨rfl, fun _ => Iff.rfl, fun a b h => congrArg (denote A) (Subtype.ext h)⟩⟩

/-- 每个小类型都有表示，并有统一的依赖类型构造。这些运算在族上逐点使用。 -/
def Closed : Prop :=
  (∀ X : Type, ∃ A : Ty, Nonempty (El A ≃ X)) ∧
  (∃ piTy sigmaTy : (A : Ty) → (El A → Ty) → Ty, ∀ A B,
    Nonempty (El (piTy A B) ≃ ((x : El A) → El (B x))) ∧
    Nonempty (El (sigmaTy A B) ≃ ((x : El A) × El (B x)))) ∧
  (∃ idTy : (A : Ty) → El A → El A → Ty, ∀ A x y,
    Nonempty (El (idTy A x y) ≃ PLift (x = y)))

/-- 对典范同构的路径归纳，含命题性的反身计算律。 -/
def CanonicalInduction : Prop :=
  ∀ (A : Ty) (P : (B : Ty) → {e : El A ≃ El B // Canonical A B e} → Type)
    (d : P A (idToCanonical A A ⟨rfl⟩)),
    ∃ J : (B : Ty) → (e : {e : El A ≃ El B // Canonical A B e}) → P B e,
      J A (idToCanonical A A ⟨rfl⟩) = d

/-- 同一表达式语言上有同构但不相等的类型，也有任何载体相等都不能实现的自同构。 -/
def Strict : Prop :=
  (∃ A B : Ty, A.Expr = B.Expr ∧ Nonempty (El A ≃ El B) ∧ A ≠ B) ∧
  (∃ (A : Ty) (e : El A ≃ El A), ∀ h : El A = El A, e ≠ Equiv.cast h)

section Fractions

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

def legal (p : R × R) : Prop := IsUnit (algebraMap R S p.2)

noncomputable def fraction (p : {p // legal R S p}) : S :=
  algebraMap R S p.val.1 * Ring.inverse (algebraMap R S p.val.2)

noncomputable def loc : Ty :=
  ⟨R × R, legal R S, Setoid.ker (fraction R S)⟩

noncomputable def readFraction : El (loc R S) → S :=
  Setoid.kerLift (fraction R S)

end Fractions

def Localizations : Prop :=
  ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (M N : Submonoid R) [IsLocalization M S] [IsLocalization N T],
    Function.Bijective (readFraction R S) ∧ Function.Bijective (readFraction R T) ∧
    ∀ e : S ≃ T, (∃ f : S ≃ₐ[R] T, ∀ x, f x = e x) ↔
      ∃ p : loc R S = loc R T, ∀ x : El (loc R S),
        readFraction R T (cast (congrArg El p) x) = e (readFraction R S x)

theorem main :
    Closed ∧
    (∀ A B : Ty, Function.Bijective (idToCanonical A B)) ∧
    CanonicalInduction ∧
    (∀ (A B : Ty) (e : El A ≃ El B), Canonical A B e →
      ∃ h : El A = El B, e = Equiv.cast h ∧
        ∀ (P : (X : Type) → X → Type) (x : El A), P (El A) x = P (El B) (e x)) ∧
    (∀ (Γ : Type 1) (A B : Γ → Ty) (e : ∀ γ, El (A γ) ≃ El (B γ)),
      (∀ γ, Canonical (A γ) (B γ) (e γ)) ↔
        ∃ p : A = B, ∀ γ, e γ = Equiv.cast (congrFun (congrArg (fun C : Γ → Ty =>
          fun i => El (C i)) p) γ)) ∧
    Strict ∧ Localizations := by sorry

end OMA.S_mo_376168_c2
