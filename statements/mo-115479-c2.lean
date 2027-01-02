-- corrects: mo-115479
import Mathlib

/-!
# 最小整数相关性测试集
https://mathoverflow.net/questions/115479

把输入向量作为列，行用 Bool 编码正负号。对每个非零整数法向量，
取其过原点的超平面与符号立方体的交集。按包含关系取极大交集，
只计非空且能区分任意两个列指标的交集，每个不同交集计一次。
主定理断言这一计数恰好等于对所有输入通用的最小测试集大小。
-/

namespace OMA.S_mo_115479_c2

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Coeff (n : ℕ) := Fin n → ℤ

def sign (b : Bool) : ℤ := if b then 1 else -1

def zeros {n : ℕ} (k : Coeff n) : Finset (Row n) :=
  Finset.univ.filter fun r => ∑ i, k i * sign (r i) = 0

def separates {n : ℕ} (s : Finset (Row n)) : Prop :=
  ∀ i j : Fin n, (∀ r ∈ s, r i = r j) → i = j

def sectionOfCube {n : ℕ} (s : Finset (Row n)) : Prop :=
  ∃ k : Coeff n, k ≠ 0 ∧ zeros k = s

noncomputable def maximalSections (n : ℕ) : Finset (Finset (Row n)) := by
  classical
  exact Finset.univ.filter fun s => s.Nonempty ∧ separates s ∧ Maximal sectionOfCube s

def tests {n : ℕ} (T : Finset (Coeff n)) : Prop :=
  (∀ k ∈ T, k ≠ 0) ∧
  ∀ x : Fin n → Fin n → ℤ, Function.Injective x →
    (∀ i j, x i j = 1 ∨ x i j = -1) →
    (∃ k : Coeff n, k ≠ 0 ∧ ∀ j, ∑ i, k i * x i j = 0) →
    ∃ k ∈ T, ∀ j, ∑ i, k i * x i j = 0

theorem main : ∀ n : ℕ, IsLeast {m : ℕ | ∃ T : Finset (Coeff n), tests T ∧ T.card = m}
    (maximalSections n).card := by sorry

end OMA.S_mo_115479_c2
