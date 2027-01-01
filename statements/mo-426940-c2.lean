-- corrects: mo-426940
import Mathlib

/-!
# Rowmotion of matroids
原题 https://mathoverflow.net/questions/426940/rowmotion-of-matroids

给出对所有整数 n 的有向图判据。顶点为 (i,S)，0 ≤ i ≤ |n|，S 是底集的子集。
第零层预先标记 A。正数 n 时，从非零层可以在同层严格扩大集合，
或下降一层并取任意子集（允许不变）。负数 n 时反转包含关系。
在非零层，标记点不能走到标记点，每个未标记点都能走到某个标记点。
这就是固定边界的图核条件。只需检查顶层标记点非空且满足基交换。
图的边与 A 无关，判据不使用反链上的循环操作。
-/

namespace OMA.S_mo_426940_c2

def Anti {P : Type} [PartialOrder P] (A : Set P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

def plus {P : Type} [PartialOrder P] (A : Set P) : Set P :=
  {x | Minimal (fun z => ¬ ∃ y ∈ A, z ≤ y) x}

def Bases {X : Type} (B : Set (Set X)) : Prop :=
  B.Nonempty ∧ ∀ R ∈ B, ∀ S ∈ B, ∀ r ∈ R \ S,
    ∃ s ∈ S \ R, insert s (R \ {r}) ∈ B

/-- 对 n ≥ 0，用正向像的原像表示负次迭代。 -/
def NMatroid {X : Type} (n : ℤ) (A : Set (Set X)) : Prop :=
  Anti A ∧ if 0 ≤ n then ∃ B, Anti B ∧ Bases B ∧ plus^[n.natAbs] B = A
    else Bases (plus^[n.natAbs] A)

/-- 以给定偏序为准，同层走向严格较小点，下一层走向弱较大点。 -/
def KernelTest {P : Type} [PartialOrder P] (d : ℕ) (A : Set P)
    (test : Set P → Prop) : Prop :=
  ∃ K : ℕ → Set P, K 0 = A ∧ test (K d) ∧
    ∀ i < d, ∀ x, x ∈ K (i+1) ↔
      (∀ y, y < x → y ∉ K (i+1)) ∧ (∀ y, x ≤ y → y ∉ K i)

def GraphCriterion {X : Type} (n : ℤ) (A : Set (Set X)) : Prop :=
  if 0 ≤ n then KernelTest (P := (Set X)ᵒᵈ) n.natAbs A (Bases (X := X))
  else KernelTest n.natAbs A Bases

theorem main : ∀ (X : Type) [Finite X] (n : ℤ) (A : Set (Set X)),
    NMatroid n A ↔ Anti A ∧ GraphCriterion n A := by sorry

end OMA.S_mo_426940_c2
