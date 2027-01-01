-- corrects: mo-475923
import Mathlib

/-!
# One step forward, one step back
https://mathoverflow.net/questions/475923

每轮先联合抽取所有人的预测，再揭晓独立的公平比特。历史按最近一轮在前排列。
允许任意相关的联合预测分布，连同全部历史和当前分数作为决策依据。
期望为各截断期望的上确界，允许无穷大。

对每个人数和目标，给出仅含有限运算的二进有理系数所成的非负级数，
以及只比较这些有限量的选招规则。每个位置可独立任选在任意大深度
仍胜出的动作。更一般地，刻画所有最优历史随机策略在可达节点上的支撑。

另给出人数的严格边际收益、达到最短时间的精确门槛，以及对数级人数效应。
若 K = r + d 且 K + 4 ≥ 4·2^d，则从 2^r 人到 2^K 人有闭式解
K + 2(1 − n/2^K)。特别地，K ≥ 4 时这覆盖了人数区间的整个上半段。
分段上界中可取 m 为 K 与 ⌊log₂ n⌋ 的较小者，s 为 ⌈K/m⌉。
-/
namespace OMA.S_mo_475923_c2
noncomputable section
open scoped ENNReal

abbrev Pos (n : ℕ) := Fin n → ℤ
abbrev Act (n : ℕ) := Fin n → Bool
abbrev Hist (n : ℕ) := List (Act n × Bool)

variable {n : ℕ}

def hit (K : ℕ) (x : Pos n) : Prop := ∃ i, (K : ℤ) ≤ x i

def move (x : Pos n) (a : Act n) (b : Bool) : Pos n :=
  fun i => if a i = b then x i + 1 else x i - 1

structure Policy (n : ℕ) where
  w : Hist n → Pos n → Act n → ℝ
  pos : ∀ h x a, 0 ≤ w h x a
  total : ∀ h x, ∑ a, w h x a = 1

def pureRule (f : Pos n → Act n) : Policy n := by
  classical
  exact ⟨fun _ x a => if a = f x then 1 else 0, by intros; split <;> norm_num, by simp⟩

open Classical in
def cost (K : ℕ) (p : Policy n) : ℕ → Hist n → Pos n → ℝ
  | 0, _, _ => 0
  | d+1, h, x => if hit K x then 0 else
    ∑ a, p.w h x a * (1 + (cost K p d ((a,true)::h) (move x a true) +
      cost K p d ((a,false)::h) (move x a false)) / 2)

def expected (K : ℕ) (p : Policy n) (x : Pos n) : ℝ≥0∞ :=
  ⨆ d, ENNReal.ofReal (cost K p d [] x)

inductive Reach (K : ℕ) (p : Policy n) (x : Pos n) : Hist n → Pos n → Prop
  | start : Reach K p x [] x
  | step {h y a} (b : Bool) : Reach K p x h y → ¬ hit K y → 0 < p.w h y a →
      Reach K p x ((a,b)::h) (move y a b)

def charge (v : Pos n → ℝ) (x : Pos n) (a : Act n) : ℝ :=
  1 + (v (move x a true) + v (move x a false)) / 2

/- 有限递推。第 d 层的量均为分母可取 2^d 的有理数。 -/
open Classical in
def tree (K : ℕ) : ℕ → Pos n → ℝ
  | 0, _ => 0
  | d+1, x => if hit K x then 0 else
    Finset.univ.inf' Finset.univ_nonempty (charge (tree K d) x)

def term (K d : ℕ) (x : Pos n) := tree K (d+1) x - tree K d x

def time (K : ℕ) (x : Pos n) : ℝ := ∑' d, term K d x

/-- 仅用有限树比较选招，各位置独立选择。 -/
def recurring (K : ℕ) (x : Pos n) (a : Act n) : Prop :=
  ∀ d : ℕ, ∃ e ≥ d, ∀ b, charge (tree K e) x a ≤ charge (tree K e) x b

/-- 对任一深度和严格有理下界，都能在另一棵有限树上超过这个下界。 -/
def passes (K : ℕ) (x : Pos n) (a : Act n) : Prop :=
  ∀ (d : ℕ) (q : ℚ), (q : ℝ) < charge (tree K d) x a → ∃ e, (q : ℝ) < tree K e x

def startTime (n K : ℕ) := time K (0 : Pos n)

theorem main :
    ∀ n K : ℕ, 2 ≤ n → 0 < K →
    (∀ x : Pos n,
      (∀ d, 0 ≤ term K d x) ∧ HasSum (fun d => term K d x) (time K x) ∧
      (∃ a, recurring K x a) ∧
      (∀ p : Policy n, ENNReal.ofReal (time K x) ≤ expected K p x) ∧
      (∀ p : Policy n, expected K p x = ENNReal.ofReal (time K x) ↔
        ∀ h y, Reach K p x h y → ¬ hit K y → ∀ a, 0 < p.w h y a → passes K y a)) ∧
    (∀ f : Pos n → Act n, (∀ x, recurring K x (f x)) →
      ∀ x, expected K (pureRule f) x = ENNReal.ofReal (time K x)) ∧
    (K : ℝ) ≤ startTime n K ∧
    (startTime n K = (K : ℝ) ↔ 2^K ≤ n) ∧
    (n < 2^K → startTime (n+1) K + 2 / (2:ℝ)^K ≤ startTime n K) ∧
    (∀ r d : ℕ, K = r+d → 4 * 2^d ≤ K+4 → 2^r ≤ n → n ≤ 2^K →
      startTime n K = (K:ℝ) + 2 * (1 - (n:ℝ) / (2:ℝ)^K)) ∧
    (K:ℝ)^2 / (2 * Real.log ((n:ℝ)+1)) ≤ startTime n K ∧
    (∀ m s : ℕ, 2^m ≤ n → K ≤ m*s → startTime n K ≤ (m:ℝ) * (s:ℝ)^2) := by
  sorry

end
end OMA.S_mo_475923_c2
