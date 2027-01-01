-- corrects: mo-279257
import Mathlib

/-!
# 任意有限不可约马尔可夫链上的往返时间最优运输
原题 https://mathoverflow.net/questions/279257

沿用 mo-279257 的截断击中时间。用全一矩阵作秩一修正，只需转移矩阵，
一次求逆算出全部往返成本。运输部分通过目标点的价格迭代计算原始距离，
允许有环、非可逆、周期链及带零分量的边际。

每轮把每行的质量送至成本加价格最小的列，按列偏差更新价格。
累计对偶值的均值给出下界。对平均运输矩阵缩列并补回缺口，得到可行上界。
在实数算术模型下，缓存各行最小点和列和，每轮只需 O(n²) 次运算与比较。
对任意绝对误差 ε > 0，取至少一轮且 T ε² ≥ 2 n D² 即可，D 为最大往返时间。
给出的是带误差证书的近似算法，未声称有限轮精确或优于所有数值方法。
-/

open Matrix Filter
open scoped Topology

namespace OMA.S_mo_279257_c2
noncomputable section

def Coupled {V : Type} [Fintype V] (p q : V → ℝ) (γ : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ γ x y) ∧ (∀ x, ∑ y, γ x y = p x) ∧ (∀ y, ∑ x, γ x y = q y)

def cost {V : Type} [Fintype V] (c γ : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, γ x y * c x y

variable {State : Type} [Fintype State] [DecidableEq State]

def Irreducible (P : Matrix State State ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => 0 < P x y) i j

def kernel (P : Matrix State State ℝ) : Matrix State State ℝ :=
  1 - P + Matrix.of (fun _ _ => 1)

def fundamental (P : Matrix State State ℝ) : Matrix State State ℝ := (kernel P)⁻¹

def hitting (P : Matrix State State ℝ) (i j : State) : ℝ :=
  (fundamental P j j - fundamental P i j) / (∑ k, fundamental P k j)

def IsHittingTime (P : Matrix State State ℝ) (j : State) (v : State → ℝ) : Prop :=
  v j = 0 ∧ ∀ i, i ≠ j → v i = 1 + (P *ᵥ v) i

/-- The first-step recursion for the expected hitting time truncated at n. -/
def truncated (P : Matrix State State ℝ) (j : State) : ℕ → State → ℝ
  | 0 => 0
  | n + 1 => fun i => if i = j then 0 else 1 + (P *ᵥ truncated P j n) i

structure Chain {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1
  irreducible : Irreducible P

variable {V : Type} [Fintype V]

def commute [DecidableEq V] (P : Matrix V V ℝ) (i j : V) : ℝ :=
  hitting P i j + hitting P j i

def diameter [Nonempty V] (c : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    Finset.univ.sup' Finset.univ_nonempty (c i)

def col (B : V → V → ℝ) (j : V) : ℝ := ∑ i, B i j

/-- 每个源点独立扫描一行，平局任选。 -/
def cheapest [Nonempty V] (c : V → V → ℝ) (v : V → ℝ) (i : V) : V :=
  (Finset.univ.exists_min_image (fun j => c i j + v j) Finset.univ_nonempty).choose

def dispatch [Nonempty V] [DecidableEq V] (c : V → V → ℝ) (p v : V → ℝ) (i j : V) : ℝ :=
  if j = cheapest c v i then p i else 0

def price (q : V → ℝ) (η : ℝ) (t : ℕ) (B : V → V → ℝ) (j : V) : ℝ :=
  η * (col B j - t * q j)

def dualValue (c A : V → V → ℝ) (q v : V → ℝ) : ℝ :=
  cost c A + ∑ j, v j * (col A j - q j)

/-- 保存累计流量和累计对偶值，价格由累计流量直接计算。 -/
def run [Nonempty V] [DecidableEq V] (c : V → V → ℝ) (p q : V → ℝ) (η : ℝ) :
    ℕ → (V → V → ℝ) × ℝ
  | 0 => (0, 0)
  | t + 1 =>
    let prev := run c p q η t
    let v := price q η t prev.1
    let A := dispatch c p v
    (prev.1 + A, prev.2 + dualValue c A q v)

def average (B : V → V → ℝ) (T : ℕ) (i j : V) : ℝ := B i j / T

/-- 保留每列中不超出目标边际的部分。 -/
def keep (B : V → V → ℝ) (q : V → ℝ) (i j : V) : ℝ :=
  B i j * (min (col B j) (q j) / col B j)

/-- 按行列缺口的乘积补足余量。总缺口为零时补量为零。 -/
def repair (B : V → V → ℝ) (p q : V → ℝ) (i j : V) : ℝ :=
  let K := keep B q
  K i j + (p i - ∑ y, K i y) * (q j - col K j) / (∑ y, (q y - col K y))

def plan [Nonempty V] [DecidableEq V] (c : V → V → ℝ) (p q : V → ℝ) (ε : ℝ) (T : ℕ) :=
  repair (average (run c p q (ε / 2) T).1 T) p q

def lower [Nonempty V] [DecidableEq V] (c : V → V → ℝ) (p q : V → ℝ) (ε : ℝ) (T : ℕ) :=
  (run c p q (ε / 2) T).2 / T

def rounds [Nonempty V] (c : V → V → ℝ) (ε : ℝ) : ℕ :=
  max 1 ⌈2 * (Fintype.card V : ℝ) * diameter c ^ 2 / ε ^ 2⌉₊

theorem main :
    ∀ {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
      (P : Matrix S S ℝ), Chain P →
      IsUnit (kernel P) ∧
      (∀ i j, Tendsto (fun t => truncated P j t i) atTop (𝓝 (hitting P i j))) ∧
      ∀ p q : S → ℝ, (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
        (∑ i, p i) = 1 → (∑ j, q j) = 1 →
        let c := commute P
        ∃ γ, Coupled p q γ ∧ (∀ μ, Coupled p q μ → cost c γ ≤ cost c μ) ∧
          Tendsto (fun ε => lower c p q ε (rounds c ε)) (𝓝[>] 0) (𝓝 (cost c γ)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, rounds c ε ≤ T →
            Coupled p q (plan c p q ε T) ∧
            lower c p q ε T ≤ cost c γ ∧
            cost c γ ≤ cost c (plan c p q ε T) ∧
            cost c (plan c p q ε T) ≤ lower c p q ε T + ε := by sorry

end
end OMA.S_mo_279257_c2
