-- corrects: mo-440796
import Mathlib

/-!
MathOverflow 440796 的抽球解释

初始有一黑三白。每轮等概率无序抽出两个不同的球，丢弃后补入一黑三白。
每次抽取前从零开始编号，黑球排在前面。历史按从新到旧的次序记录抽出的编号对。
统计量是黑球数减一。抽出双白使它增加一，混色使它不变，双黑使它减少一。

第一式给出各终态的历史数。公共因子可以看成每轮另选一对位置的方式数，
第 i 轮从 i+2 个位置中选两个（i 从 1 开始）。第二式逐条历史计算能到达 k
的下一次抽法数。第三式按最后一次抽取分解历史总数。代入第一式并约去前 n 轮
的公共因子，剩下的正是原题左侧的二项式系数和右侧的三个系数。
-/

namespace OMA.S_mo_440796_c2
open Finset

def N (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * ((n+1).choose k : ℚ) / (k + 1 : ℚ)

def draws (n : ℕ) := (range (2*n+4)).powersetCard 2

def histories : ℕ → Finset (List (Finset ℕ))
  | 0 => {[]}
  | n+1 => (draws n ×ˢ histories n).image (fun p => p.1 :: p.2)

def score : List (Finset ℕ) → ℕ
  | [] => 0
  | p :: l =>
    let j := score l
    if p ⊆ range (j+1) then j-1
    else if Disjoint p (range (j+1)) then j+1 else j

def H (n k : ℕ) : ℕ := ((histories n).filter fun l => score l = k).card

def decorations (n : ℕ) : ℕ := ∏ i ∈ range n, (i+3).choose 2

theorem main :
    (∀ n k : ℕ, (H n k : ℚ) = decorations n * N n k) ∧
    (∀ n k : ℕ, ∀ l ∈ histories n,
      (∑ p ∈ draws n, if score (p :: l) = k then 1 else 0 : ℕ) =
      (if k = 0 then 0 else (2*n+4-k).choose 2 * (if score l = k-1 then 1 else 0)) +
      (k+1)*(2*n+3-k) * (if score l = k then 1 else 0) +
      (k+2).choose 2 * (if score l = k+1 then 1 else 0)) ∧
    (∀ n k : ℕ, H (n+1) k =
      (if k = 0 then 0 else (2*n+4-k).choose 2 * H n (k-1)) +
      (k+1)*(2*n+3-k) * H n k + (k+2).choose 2 * H n (k+1)) := by sorry

end OMA.S_mo_440796_c2
