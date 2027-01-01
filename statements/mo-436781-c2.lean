-- corrects: mo-436781
import Mathlib

/-!
# 两点之间的不可约子连续统与可数选择

原题 https://mathoverflow.net/questions/436781
在经典逻辑下，可数选择已经足够。将排中律和可数选择显式列为前提，
使整份证明在 Lean 中可以独立检查是否依赖 Classical.choice。

为避开实数实现的公理依赖，用非负实数的二进有理上切给出度量。
`d n k p q` 表示 dist(p,q) < k / 2^n。尺度相容性保证同一阈值的不同
表示等价；向上封闭和无最小元使上切精确表示严格不等式。每个普通度量
都按此式给出这样的 d，半径 2^(-n) 的球在每点构成邻域基。
紧致性采用任意开覆盖有有限子覆盖的定义，连通性采用相对开覆盖判据。
-/

namespace OMA.S_mo_436781_c2

def CountableChoice : Prop :=
  ∀ (A : Type) (R : ℕ → A → Prop), (∀ n, ∃ a, R n a) → ∃ f : ℕ → A, ∀ n, R n (f n)

variable {X : Type}

structure DyadicMetric (d : ℕ → ℕ → X → X → Prop) : Prop where
  nonneg : ∀ n p q, ¬ d n 0 p q
  finite : ∀ p q, ∃ k, d 0 k p q
  upper : ∀ n k l p q, k ≤ l → d n k p q → d n l p q
  scale : ∀ n k m p q, d n k p q ↔ d (n + m) (k * 2 ^ m) p q
  rounded : ∀ n k p q, d n k p q → ∃ m j, j + 1 = k * 2 ^ m ∧ d (n + m) j p q
  diag : ∀ n p, d n 1 p p
  sep : ∀ p q, p ≠ q → ∃ n, ¬ d n 1 p q
  symm : ∀ n k p q, d n k p q → d n k q p
  triangle : ∀ n k l p q r, d n k p q → d n l q r → d n (k + l) p r

variable (d : ℕ → ℕ → X → X → Prop)

def OpenSet (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ n, ∀ q, d n 1 p q → q ∈ U

def Compact (S : Set X) : Prop :=
  ∀ (I : Type) (U : I → Set X), (∀ i, OpenSet d (U i)) →
    (∀ p ∈ S, ∃ i, p ∈ U i) →
    ∃ l : List I, ∀ p ∈ S, ∃ i ∈ l, p ∈ U i

def Connected (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ U V : Set X, OpenSet d U → OpenSet d V →
    (∀ p ∈ S, p ∈ U ∨ p ∈ V) →
    (∃ p ∈ S, p ∈ U) → (∃ q ∈ S, q ∈ V) → ∃ r ∈ S, r ∈ U ∧ r ∈ V

def Joins (x y : X) (K : Set X) : Prop :=
  x ∈ K ∧ y ∈ K ∧ Compact d K ∧ Connected d K

theorem main : (∀ P : Prop, P ∨ ¬ P) → CountableChoice →
    ∀ (X : Type) (d : ℕ → ℕ → X → X → Prop), DyadicMetric d →
    Compact d Set.univ → Connected d Set.univ →
    ∀ x y : X, ∃ K : Set X, Joins d x y K ∧ ∀ L : Set X, L ⊆ K → Joins d x y L → K ⊆ L := by sorry

end OMA.S_mo_436781_c2
