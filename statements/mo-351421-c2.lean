-- corrects: mo-351421
import Mathlib

/-!
# Keel 关系格的整系数表示及商模的一阶群上同调

原题 https://mathoverflow.net/questions/351421

采用题中给出的 Keel 表示。用子集上的整数函数记录边界除子的系数，
互补的两项相等，因而每个无序划分只有一个自由系数。空集和单点集
及其补集不对应边界除子，系数为零。记此置换格为 B，则
H²(M̄₀,ₙ, ℤ) = B / K，作用为全部标号的置换。

对四个互异标号，ij|kl 与 ik|jl 两个边界和之差在 S 上的系数为
(xᵢ - xₗ)(xⱼ - xₖ)，其中 xᵢ 表示 i ∈ S 的示性函数。
展开就是下面的四项式。遍历有序四元组也包括第三种配对。

前两项将 K 等变地识别为完全图的无符号关联映射 ℤ[边] → ℤ[顶点] 的核。
边权 a 只用到在二元子集上的取值。每个顶点的入射边权和须为零，
且这 n 个方程已足够。逆映射把 S 内所有边的权重之和赋给 S。
最后一项以代表元写出 H¹(Sₙ, B / K) = 0。任取余循环的逐项提升 z，
余循环等式在模 K 意义下成立，结论给出同一个 b 使其成为余边界。
-/

namespace OMA.S_mo_351421_c2

abbrev Coeff (n : ℕ) := Finset (Fin n) → ℤ

def SymmetricCut {n : ℕ} (f : Coeff n) : Prop :=
  ∀ S, f Sᶜ = f S

def Boundary {n : ℕ} (f : Coeff n) : Prop :=
  SymmetricCut f ∧ f ∅ = 0 ∧ ∀ i, f {i} = 0

def edge {n : ℕ} (i j : Fin n) : Coeff n :=
  fun S => if i ∈ S ∧ j ∈ S then 1 else 0

def K (n : ℕ) : Submodule ℤ (Coeff n) :=
  Submodule.span ℤ {r | ∃ i j k l : Fin n,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    r = edge i j + edge k l - edge i k - edge j l}

def expandPairs {n : ℕ} (f : Coeff n) : Coeff n :=
  fun S => ∑ T ∈ S.powersetCard 2, f T

def incidence {n : ℕ} (a : Coeff n) (i : Fin n) : ℤ :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, if i ∈ T then a T else 0

def relabel {n : ℕ} (g : Equiv.Perm (Fin n)) (f : Coeff n) : Coeff n :=
  fun S => f (S.map g.symm.toEmbedding)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ r ∈ K n, Boundary r ∧ expandPairs r = r ∧ ∀ g, relabel g r ∈ K n) ∧
    (∀ a : Coeff n,
      (∀ T : Finset (Fin n), T.card = 2 → expandPairs a T = a T) ∧
      (expandPairs a ∈ K n ↔ ∀ i, incidence a i = 0) ∧
      (∀ g, expandPairs (relabel g a) = relabel g (expandPairs a))) ∧
    (∀ z : Equiv.Perm (Fin n) → Coeff n,
      (∀ g, Boundary (z g)) →
      (∀ g h, z (g * h) - z g - relabel g (z h) ∈ K n) →
      ∃ b : Coeff n, Boundary b ∧ ∀ g, z g - (b - relabel g b) ∈ K n) := by sorry

end OMA.S_mo_351421_c2
