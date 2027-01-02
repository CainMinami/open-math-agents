-- corrects: mo-482783
import Mathlib

/-!
# 幂集交运算的关系代数
原题 https://mathoverflow.net/questions/482783

用集合值映射表示任意关系。原帖右端的直接像在多值情形采用 Rel 上的
Barr（Egli–Milner）提升。即每行都遇到 V，且 V 的每个元素都来自某一行。
对函数图像，这唯一确定了通常的直接像。second 表示提升后再与 R 作关系复合。
这里只研究原帖写出的代数律，不预设交运算的自然性。

严格代数恰为至多一点的载体上的全关系。两种弱代数用超图的横截集刻画。
固定 S 和 B，考察包含 S 的输入 U。lax 检验保留输出包含于 B 的行，
oplax 检验保留输出与 B 相交的行。若这些输入能分离 S 外的每一点，
则前者要求 S 的每个结果能由 B 内的某个横截集产生。后者在保留行的输出
覆盖 B 时要求 B 的每个结果也是 S 的结果。两个判据都只遍历子集对，
无需遍历任意子集族。在 n 点集上只需考察 4^n 对，而原律有 2^(2^n) 个族。
-/

namespace OMA.S_mo_482783_c2

variable {X : Type}

def liftRel (R : Set X → Set X) (F : Set (Set X)) (V : Set X) : Prop :=
  (∀ U ∈ F, ∃ y ∈ V, y ∈ R U) ∧ (∀ y ∈ V, ∃ U ∈ F, y ∈ R U)

def second (R : Set X → Set X) (F : Set (Set X)) : Set X :=
  {x | ∃ V, liftRel R F V ∧ x ∈ R V}

def StrictAlg (R : Set X → Set X) : Prop :=
  (∀ x, R {x} = {x}) ∧ ∀ F, R (⋂₀ F) = second R F

def LaxAlg (R : Set X → Set X) : Prop :=
  (∀ x, x ∈ R {x}) ∧ ∀ F, R (⋂₀ F) ⊆ second R F

def OplaxAlg (R : Set X → Set X) : Prop :=
  (∀ x, R {x} ⊆ {x}) ∧ ∀ F, second R F ⊆ R (⋂₀ F)

def Separates (S : Set X) (p : Set X → Prop) : Prop :=
  ∀ z ∉ S, ∃ U, S ⊆ U ∧ p U ∧ z ∉ U

def Covers (R : Set X → Set X) (S B : Set X) (p : Set X → Prop) : Prop :=
  ∀ y ∈ B, ∃ U, S ⊆ U ∧ p U ∧ y ∈ R U

def Hits (A B : Set X) : Prop := ∃ y ∈ B, y ∈ A

def TransversalLaw (R : Set X → Set X) : Prop :=
  (∀ x, x ∈ R {x}) ∧ ∀ S B : Set X,
    Separates S (fun U => R U ⊆ B) →
    ∀ x ∈ R S, ∃ V ⊆ B, x ∈ R V ∧ ∀ U, S ⊆ U → R U ⊆ B → Hits (R U) V

def ClosureLaw (R : Set X → Set X) : Prop :=
  (∀ x, R {x} ⊆ {x}) ∧ ∀ S B : Set X,
    Separates S (fun U => Hits (R U) B) →
    Covers R S B (fun U => Hits (R U) B) → R B ⊆ R S

theorem main : ∀ (X : Type) (R : Set X → Set X),
    (StrictAlg R ↔ Subsingleton X ∧ ∀ S, R S = Set.univ) ∧
    (LaxAlg R ↔ TransversalLaw R) ∧
    (OplaxAlg R ↔ ClosureLaw R) := by sorry

end OMA.S_mo_482783_c2
