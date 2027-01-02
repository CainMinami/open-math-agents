-- corrects: mo-455028
import Mathlib

/-!
# 可表示柱状代数的统一有限模式公理化
https://mathoverflow.net/questions/455028

采用等式模式的通常含义。维度用坐标集 I 表示（包括各小序数的底集）。
一个模式有有限多个互异的坐标参数，允许对它们作任意单射重命名。
同一参数的重复出现表示相同坐标。布尔并可由交和补表达。
可表示指可以嵌入一族全柱状集合代数的乘积，等价地，集合代数同态能分离任意两个元素。
直接断言不存在适用于所有维度的有限模式集，不预设固定维的非有限公理化定理。
-/

namespace OMA.S_mo_455028_c2

structure Ops (I A : Type) where
  c : I → A → A
  d : I → I → A

variable {I A U : Type} [BooleanAlgebra A]

def IsCA (o : Ops I A) : Prop :=
  (∀ i, o.c i ⊥ = ⊥) ∧
  (∀ i x, x ≤ o.c i x) ∧
  (∀ i x y, o.c i (x ⊓ o.c i y) = o.c i x ⊓ o.c i y) ∧
  (∀ i j x, o.c i (o.c j x) = o.c j (o.c i x)) ∧
  (∀ i, o.d i i = ⊤) ∧
  (∀ i j k, k ≠ i → k ≠ j → o.d i j = o.c k (o.d i k ⊓ o.d k j)) ∧
  (∀ i j x, i ≠ j → o.c i (o.d i j ⊓ x) ⊓ o.c i (o.d i j ⊓ xᶜ) = ⊥)

def Away (i : I) (x y : I → U) : Prop := ∀ j, j ≠ i → x j = y j

def full (I U : Type) : Ops I (Set (I → U)) where
  c i X := {x | ∃ y ∈ X, Away i x y}
  d i j := {x | x i = x j}

structure HomOn (o : Ops I A) (s : Set I) (f : A → Set (I → U)) : Prop where
  zero : f ⊥ = ⊥
  meet : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  neg : ∀ a, f aᶜ = (f a)ᶜ
  cyl : ∀ i ∈ s, ∀ a, f (o.c i a) = (full I U).c i (f a)
  diag : ∀ i ∈ s, ∀ j ∈ s, f (o.d i j) = (full I U).d i j

def Representable (o : Ops I A) : Prop :=
  ∀ a b : A, a ≠ b → ∃ (U : Type) (f : A → Set (I → U)), HomOn o Set.univ f ∧ f a ≠ f b

inductive Term (J : Type) where
  | var (n : ℕ)
  | zero
  | meet (x y : Term J)
  | neg (x : Term J)
  | cyl (i : J) (x : Term J)
  | diag (i j : J)

def Term.eval {J : Type} (o : Ops I A) (ρ : J → I) (v : ℕ → A) : Term J → A
  | .var n => v n
  | .zero => ⊥
  | .meet x y => x.eval o ρ v ⊓ y.eval o ρ v
  | .neg x => (x.eval o ρ v)ᶜ
  | .cyl i x => o.c (ρ i) (x.eval o ρ v)
  | .diag i j => o.d (ρ i) (ρ j)

structure Schema where
  arity : ℕ
  lhs : Term (Fin arity)
  rhs : Term (Fin arity)

def Satisfies (o : Ops I A) (e : Schema) : Prop :=
  ∀ (ρ : Fin e.arity ↪ I) (v : ℕ → A), e.lhs.eval o ρ v = e.rhs.eval o ρ v

theorem main :
    ¬ ∃ book : List Schema, ∀ (I A : Type) [BooleanAlgebra A] (o : Ops I A),
      IsCA o → (Representable o ↔ ∀ e ∈ book, Satisfies o e) := by
  sorry

end OMA.S_mo_455028_c2
