-- corrects: mo-241921
import Mathlib

/-!
# Yoneda 与带唯一存在量词的 Horn 子句

https://mathoverflow.net/questions/241921

D 给出图式的排序与一元运算。复合项可合并为一支箭头，变量本身用恒等箭头表示。
子句为 ∀ x, (⋀ E(x)) → ∃! y, ⋀ R(x,y)，其中唯一性针对整个元组。
取空见证族和单个结论等式即为普通等式 Horn 子句。允许任意小的变量族和合取。

例如，单态性用 f x = f x' → x = x' 表示，同构性用 ∀ b, ∃! a, f a = b 表示。
极限的前件是锥的相容等式，后件是各投影等式，唯一见证是到锥顶的箭头。
经单态射 s 分解用单态性和 ∀ a, ∃! t, s t = f a 表示。
在任意范畴中，变量同时取自同一对象 X 的广义元素，故这些条件逐一给出相应的泛性质。
-/

open CategoryTheory

namespace OMA.S_mo_241921_c2

variable {D : Type 1} [Category.{0} D]

structure Equation {I : Type} (σ : I → D) where
  left : I
  right : I
  target : D
  lhs : σ left ⟶ target
  rhs : σ right ⟶ target

structure Clause (D : Type 1) [Category.{0} D] where
  inputs : Type
  witnesses : Type
  src : inputs → D
  dst : witnesses → D
  hypotheses : Set (Equation src)
  conclusions : Set (Equation (Sum.elim src dst))

def joinTuple {I J : Type} {σ : I → D} {τ : J → D} (P : D → Type)
    (x : ∀ i, P (σ i)) (y : ∀ j, P (τ j)) :
    ∀ k, P (Sum.elim σ τ k)
  | .inl i => x i
  | .inr j => y j

def Equation.onSets {I : Type} {σ : I → D} (e : Equation σ)
    (M : D ⥤ Type) (x : ∀ i, M.obj (σ i)) : Prop :=
  M.map e.lhs (x e.left) = M.map e.rhs (x e.right)

def Clause.onSets (q : Clause D) (M : D ⥤ Type) : Prop :=
  ∀ x : ∀ i, M.obj (q.src i),
    (∀ e ∈ q.hypotheses, e.onSets M x) →
    ∃! y : ∀ j, M.obj (q.dst j),
      ∀ e ∈ q.conclusions, e.onSets M (joinTuple (σ := q.src) (τ := q.dst) M.obj x y)

variable {C : Type 1} [Category.{0} C]

def Equation.atObject {I : Type} {σ : I → D} (e : Equation σ)
    (F : D ⥤ C) (X : C) (x : ∀ i, X ⟶ F.obj (σ i)) : Prop :=
  x e.left ≫ F.map e.lhs = x e.right ≫ F.map e.rhs

def Clause.Holds (q : Clause D) (F : D ⥤ C) : Prop :=
  ∀ (X : C) (x : ∀ i, X ⟶ F.obj (q.src i)),
    (∀ e ∈ q.hypotheses, e.atObject F X x) →
    ∃! y : ∀ j, X ⟶ F.obj (q.dst j),
      ∀ e ∈ q.conclusions, e.atObject F X
        (joinTuple (σ := q.src) (τ := q.dst) (fun A => X ⟶ F.obj A) x y)

theorem main : ∀ (D : Type 1) [Category.{0} D] (Γ Δ : Set (Clause D)),
    (∀ M : D ⥤ Type, (∀ q ∈ Γ, q.onSets M) → ∀ q ∈ Δ, q.onSets M) →
    ∀ (C : Type 1) [Category.{0} C] (F : D ⥤ C),
      (∀ q ∈ Γ, q.Holds F) → ∀ q ∈ Δ, q.Holds F := by
  sorry

end OMA.S_mo_241921_c2
