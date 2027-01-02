-- corrects: mo-503772
import Mathlib

/-!
# 两种 n-ineffability 的比较
https://mathoverflow.net/questions/503772

用良序的初段 A 表示 κ，对 x ∈ A，Iio x 表示 κ 以下的序数 x。
两种定义都要求 A 的序型是正则不可数基数，驻集采用 Mathlib 的 IsStationary。
每个定义中使用的函数都可任意延拓到整个环境良序 X。

当 n ≥ 2 且 κ 满足理想版本时，满足标准版本的较小基数组成驻集，
其中至少一个不满足理想版本。又因 κ 强不可达，V_κ 是 ZFC 的模型，
且包含较小基数上的所有着色和子集，故也满足标准版本的存在性公理。
Lean 形式化了不可达性、反射和严格分离，一致性推论使用上述模型论论证。

降阶步骤推广了 Otto 在 https://mathoverflow.net/a/506689 中对 n = 2 的思路。
-/

namespace OMA.S_mo_503772_c2

variable {X : Type} [LinearOrder X]

def Inside (t : Finset X) (A : Set X) : Prop := ∀ i ∈ t, i ∈ A

/-- 全域函数在指定大小的子集以外的取值无关紧要。 -/
def LeastColor (c : Finset X → Bool) (k : ℕ) (S : Set X) : Prop :=
  ∃ g : X → Bool, ∀ t : Finset X, t.card = k → Inside t S →
    ∀ x ∈ t, (∀ y ∈ t, x ≤ y) → c t = g x

/-- 用 x < y 表示无序对。每一步取同一个理想算子作用后的正集族。 -/
def PairStep (P : Set X → Prop) (S : Set X) : Prop :=
  ∀ f : X → X → Bool, ∃ T ⊆ S, P T ∧
    ∃ g : X → Bool, ∀ x ∈ T, ∀ y ∈ T, x < y → f x y = g x

open Cardinal

/-- 非驻理想的正集族。 -/
def Stationary (A S : Set X) : Prop :=
  IsStationary {x : A | x.val ∈ S}

variable [WellFoundedLT X]

def RegularUncountable (A : Set X) : Prop :=
  IsRegularCardinalOrder A ∧ ℵ₀ < #A

def Standard (A : Set X) (n : ℕ) : Prop :=
  RegularUncountable A ∧ ∀ c : Finset X → Bool,
    ∃ S ⊆ A, Stationary A S ∧ LeastColor c (n + 1) S

/-- 从非驻理想出发，连续 n 次取 PairStep。全体集为正即所得理想为真理想。 -/
def IdealIneffable (A : Set X) (n : ℕ) : Prop :=
  RegularUncountable A ∧ (PairStep^[n] (Stationary A)) A

theorem main : ∀ (X : Type) [LinearOrder X] [WellFoundedLT X]
    (A : Set X), IsLowerSet A → ∀ n : ℕ,
    (n ≤ 1 → (Standard A n ↔ IdealIneffable A n)) ∧
    (IdealIneffable A n → Standard A n) ∧
    (2 ≤ n → IdealIneffable A n →
      IsInaccessible (#A) ∧
      IsStationary {x : A | Standard (Set.Iio x.val) n} ∧
      ∃ x ∈ A, #(Set.Iio x) < #A ∧ Standard (Set.Iio x) n ∧
        ¬ IdealIneffable (Set.Iio x) n) := by sorry

end OMA.S_mo_503772_c2
