-- corrects: mo-306218
import Mathlib

/-!
# 有限个线性有序紧空间的任意子空间的维数

原题 https://mathoverflow.net/questions/306218 。按提问者的说明，各因子取序拓扑。
对可能非正规的子空间，这里采用普通开集版本。大归纳维数用不交闭集间的
分隔集递归定义（参见 V. V. Fedorchuk, Sbornik: Mathematics 195 (2004),
p. 1811, Definition 1.6 后的说明），覆盖维数用有限开覆盖的开加细定义。
不要求子空间闭或正规，也不将开集限制为函数开集。
-/

namespace OMA.S_mo_306218_c2

/-- 大归纳维数严格小于给定自然数。两侧开集之并的补集是分隔集。 -/
def largeIndLT : ℕ → (Z : Type) → [TopologicalSpace Z] → Prop
  | 0, Z, _ => IsEmpty Z
  | n + 1, Z, _ =>
    ∀ A B : Set Z, IsClosed A → IsClosed B → Disjoint A B →
      ∃ U V : Set Z, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧
        largeIndLT n (↥((U ∪ V)ᶜ : Set Z))

/-- 每个有限开覆盖都有一个有限开加细，使得每一点至多属于其中的 n + 1 个成员。 -/
def coveringDimLE (Z : Type) [TopologicalSpace Z] (n : ℕ) : Prop :=
  ∀ C : Set (Set Z), C.Finite → (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
    ∃ D : Set (Set Z), D.Finite ∧ (∀ V ∈ D, IsOpen V) ∧ ⋃₀ D = Set.univ ∧
      (∀ V ∈ D, ∃ U ∈ C, V ⊆ U) ∧ ∀ z : Z, {V ∈ D | z ∈ V}.ncard ≤ n + 1

theorem main : ∀ (n : ℕ) (X : Fin n → Type)
    [∀ i, LinearOrder (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, OrderTopology (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (Y : Set (∀ i, X i)), largeIndLT (n + 1) Y ∧ coveringDimLE Y n := by
  sorry

end OMA.S_mo_306218_c2
