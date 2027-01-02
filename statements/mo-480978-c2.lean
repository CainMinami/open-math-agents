-- corrects: mo-480978
import Mathlib

/-!
# Higher or lower? (#2)
https://mathoverflow.net/questions/480978/higher-or-lower-2

给定人数，一张有限表就能处理全部轮次。首轮阈值为 1/2，此后用公开历史和自己的数值查表。
表的分界点均为实代数数。每个信息状态下，历史概率及两种猜测与历史的联合概率
都是分段多项式，系数也是实代数数。

固定以往的策略，设 L 和 H 分别为严格偏好猜低和猜高的数值集合，只考虑历史概率为正的数值。
所有最优单阈值组成区间 [sup (L ∪ {0}), inf (H ∪ {1})]，等于阈值时可另选最优动作。
只要该区间非空，表就使用单阈值。若为空，则给出两个严格偏好反向的代数数作为证据，
表仍须对每个使该历史概率为正的数值给出最优动作。
-/
namespace OMA.S_mo_480978_c2
noncomputable section
open Set
abbrev Player (n : ℕ) := Fin n
abbrev Deal (n : ℕ) := Player n → ℝ
/-- 最新一轮排在最前。每轮记录猜高者和存活者两个集合。 -/
abbrev Hist (n : ℕ) := List (Finset (Player n) × Finset (Player n))
abbrev Policy (n : ℕ) := Hist n → Player n → ℝ → Bool
abbrev K := algebraicClosure ℚ ℝ

variable {n : ℕ}

def live : Hist n → Finset (Player n)
  | [] => Finset.univ
  | r :: _ => r.2

/-- 与其余存活者的均值作严格比较，交叉相乘消去分母。布尔值 true 表示猜高。 -/
def win (h : Hist n) (i : Player n) (b : Bool) (d : Deal n) : Prop :=
  let s := (live h).erase i
  let a := ∑ j ∈ s, d j
  if b then a < (s.card : ℝ) * d i else (s.card : ℝ) * d i < a

/-- 各轮沿用初始数值。逐人核对根据上一段历史采取的行动及由此产生的淘汰结果。 -/
def seen (σ : Policy n) : Hist n → Deal n → Prop
  | [], _ => True
  | r :: h, d => seen σ h d ∧ ∀ i : Player n,
      (i ∈ r.1 ↔ i ∈ live h ∧ σ h i (d i) = true) ∧
      (i ∈ r.2 ↔ i ∈ live h ∧ win h i (σ h i (d i)) d)

/-- 各初始数值独立服从 [0,1] 上的均匀分布，用单位区间上的累次积分计算期望。 -/
def average : List (Player n) → (Deal n → ℝ) → Deal n → ℝ
  | [], f => f
  | i :: l, f => average l (fun d => ∫ t in (0 : ℝ)..1, f (Function.update d i t))

/-- 固定玩家观察到的数值，对其余所有初始数值积分，包括已淘汰玩家。 -/
def mass (i : Player n) (E : Deal n → Prop) (x : ℝ) : ℝ := by
  classical
  exact average (Finset.univ.erase i).toList (fun d => if E d then 1 else 0)
    (Function.update (fun _ => 0) i x)

def joint (σ : Policy n) (h : Hist n) (i : Player n) (b : Bool) :=
  mass i (fun d => seen σ h d ∧ win h i b d)

def survival (σ : Policy n) (h : Hist n) (i : Player n) (b : Bool) (x : ℝ) :=
  joint σ h i b x / mass i (seen σ h) x

/-- 每个断点单独成格，以便精确处理等号。 -/
def sameCell (s : Finset ℝ) (x y : ℝ) :=
  ∀ t ∈ s, (x < t ↔ y < t) ∧ (t < x ↔ t < y)

def table {α : Type} (f : ℝ → α) : Prop :=
  ∃ s : Finset ℝ, (∀ t ∈ s, t ∈ K) ∧ ∀ x y, sameCell s x y → f x = f y

def formulas (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ → Polynomial K, table p ∧ ∀ x, f x = Polynomial.aeval x (p x)

def cutoff (a : ℝ → Bool) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, t ∈ K ∧ ∀ x ∈ Icc (0 : ℝ) 1,
    (x < t → a x = false) ∧ (t < x → a x = true)

def reversal (σ : Policy n) (h : Hist n) (i : Player n) : Prop :=
  ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ∈ K ∧ y ∈ K ∧ x < y ∧
    0 < mass i (seen σ h) x ∧ 0 < mass i (seen σ h) y ∧
    survival σ h i false x < survival σ h i true x ∧
    survival σ h i true y < survival σ h i false y

/-- 在给定自身数值后，公开历史的概率为正且猜 b 严格占优的数值集合。 -/
def strictTypes (σ : Policy n) (h : Hist n) (i : Player n) (b : Bool) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | 0 < mass i (seen σ h) x ∧
    survival σ h i (!b) x < survival σ h i b x}

/-- 固定以往的公开行动，刻画本轮所有最优单阈值。若端点逆序，区间为空。 -/
def optimalCutoffs (σ : Policy n) (h : Hist n) (i : Player n) : Prop :=
  ∃ l ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, l ∈ K ∧ u ∈ K ∧
    IsLUB (insert 0 (strictTypes σ h i false)) l ∧
    IsGLB (insert 1 (strictTypes σ h i true)) u ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (t ∈ Icc l u ↔
      ∃ tie : Bool, ∀ x ∈ Icc (0 : ℝ) 1, 0 < mass i (seen σ h) x → ∀ b,
        survival σ h i b x ≤
          survival σ h i (if x < t then false else if t < x then true else tie) x)

/-- 一旦某轮无人淘汰，重复公开猜测即可一直存活。实际游戏中存活人数不会增加。 -/
def stalled : Hist n → Prop
  | [] => False
  | r :: h => (live h).card ≤ r.2.card ∨ stalled h

def lastHigher : Hist n → Finset (Player n)
  | [] => ∅
  | r :: _ => r.1

/-- 全局共用一组有限阈值。每一行表示猜高，索引是历史、玩家以及严格低于和高于其数值的阈值集合。 -/
structure Book (n : ℕ) where
  cuts : Finset ℝ
  higher : Finset (Hist n × Player n × Finset ℝ × Finset ℝ)

def lookup (B : Book n) (h : Hist n) (i : Player n) (x : ℝ) : Bool := by
  classical
  exact if stalled h then decide (i ∈ lastHigher h) else
    decide ((h, i, B.cuts.filter (· < x), B.cuts.filter (x < ·)) ∈ B.higher)

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ B : Book n,
    (∀ t ∈ B.cuts, t ∈ K) ∧ (∀ row ∈ B.higher, row.1.length < n) ∧
    (let σ := lookup B
     (∀ i x, mass i (seen σ []) x = 1 ∧ σ [] i x = decide (1 / 2 ≤ x)) ∧
     ∀ (h : Hist n) (i : Player n),
       table (σ h i) ∧ formulas (mass i (seen σ h)) ∧ (∀ b, formulas (joint σ h i b)) ∧
       (i ∈ live h → 2 ≤ (live h).card →
         optimalCutoffs σ h i ∧ (cutoff (σ h i) ∨ reversal σ h i) ∧
         ∀ x ∈ Icc (0 : ℝ) 1, 0 < mass i (seen σ h) x →
           ∀ b, survival σ h i b x ≤ survival σ h i (σ h i x) x)) := by sorry

end
end OMA.S_mo_480978_c2
