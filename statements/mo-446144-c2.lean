-- corrects: mo-446144
import Mathlib

/-!
# 有理数上次乘性环范数的分类

https://mathoverflow.net/questions/446144

用整数分层的有理数子集作参数。参数条件只涉及有理数运算、集合包含和整数加法。
每组参数都能实现，每个范数也都有参数。强等价类由全体层在一致平移下的相互包含
决定。拓扑等价类只需看第 −1 层在非零有理数伸缩下的相互包含。

这里强等价指双向常数控制，拓扑等价指所定义的开集相同。
最后两项单独处理原题可选的整数乘性条件。
-/

namespace OMA.S_mo_446144_c2

structure IsRingNorm (N : ℚ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  definite : ∀ x, N x = 0 ↔ x = 0
  add : ∀ x y, N (x + y) ≤ N x + N y
  mul : ∀ x y, N (x * y) ≤ N x * N y

def Strong (N M : ℚ → ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ x, M x ≤ C * N x) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ x, N x ≤ C * M x)

def OpenFor (N : ℚ → ℝ) (U : Set ℚ) : Prop :=
  ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ, N (y - x) < r → y ∈ U

def SameTopology (N M : ℚ → ℝ) : Prop :=
  ∀ U : Set ℚ, OpenFor N U ↔ OpenFor M U

structure Scale where
  level : ℤ → Set ℚ
  zero : ∀ i, 0 ∈ level i
  mono : Monotone level
  cover : ∀ x, ∃ i, x ∈ level i
  sep : ∀ x, (∀ i, x ∈ level i) → x = 0
  add : ∀ i, ∀ x ∈ level i, ∀ y ∈ level i, x + y ∈ level (i + 1)
  mul : ∀ i j, ∀ x ∈ level i, ∀ y ∈ level j, x * y ∈ level (i + j)

structure Fits (A : Scale) (N : ℚ → ℝ) : Prop where
  inside : ∀ i x, N x < (2 : ℝ) ^ i → x ∈ A.level i
  outside : ∀ i x, x ∈ A.level i → N x ≤ (2 : ℝ) ^ i

def Shift (A B : Scale) : Prop :=
  ∃ k : ℤ, ∀ i, A.level i ⊆ B.level (i + k)

def Dilate (A B : Scale) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ ∀ x ∈ A.level (-1), q * x ∈ B.level (-1)

def IntMultiplicative (N : ℚ → ℝ) : Prop :=
  ∀ (z : ℤ) (x : ℚ), N (z * x) = N z * N x

theorem main :
    (∀ A : Scale, ∃ N, IsRingNorm N ∧ Fits A N) ∧
    (∀ N, IsRingNorm N → ∃ A : Scale, Fits A N) ∧
    (∀ (A B : Scale) (N M : ℚ → ℝ), IsRingNorm N → IsRingNorm M →
      Fits A N → Fits B M →
      (Strong N M ↔ Shift A B ∧ Shift B A) ∧
      (SameTopology N M ↔ Dilate A B ∧ Dilate B A)) ∧
    (∀ N, IsRingNorm N → IntMultiplicative N →
      ∃ v : AbsoluteValue ℚ ℝ, N = ⇑v ∧
        ((∀ x ≠ 0, v x = 1) ∨ v.IsEquiv Rat.AbsoluteValue.real ∨
          ∃! p : ℕ, ∃ _ : Fact p.Prime, v.IsEquiv (Rat.AbsoluteValue.padic p))) ∧
    (∀ v w : AbsoluteValue ℚ ℝ,
      (Strong v w ↔ v = w) ∧ (SameTopology v w ↔ v.IsEquiv w)) := by sorry

end OMA.S_mo_446144_c2
