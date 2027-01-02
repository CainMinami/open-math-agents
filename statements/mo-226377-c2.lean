-- corrects: mo-226377
import Mathlib

/-!
MathOverflow 226377, https://mathoverflow.net/questions/226377

输入位置是元素的标识。按真实值升序列出这些标识得到 r，均匀取遍 n! 种排列。
每次 ask 独立地以概率 p 翻转答案。对任意有限自适应比较排序给出精确子集递推，
并具体应用于从右向左构造有序后缀的插入排序。位置和秩都从零开始。
-/
namespace OMA.S_mo_226377_c2
open Finset
noncomputable section
variable {n : ℕ}
abbrev Items (n : ℕ) := List (Fin n)

def orders (s : Finset (Fin n)) : Finset (Items n) :=
  s.toList.permutations.toFinset

inductive Tree (n : ℕ) where
  | leaf (out : Items n)
  | ask (i j : Fin n) (yes no : Tree n)

def run (r : Items n) : Tree n → Items n
  | .leaf out => out
  | .ask i j y z => if r.idxOf i ≤ r.idxOf j then run r y else run r z

def Valid : Tree n → Prop
  | .leaf out => out ∈ orders univ
  | .ask i j y z => i ≠ j ∧ Valid y ∧ Valid z

def Sorting (a : Tree n) : Prop :=
  Valid a ∧ ∀ r ∈ orders univ, run r a = r

/-- 前 m 个真实最小元素中落在输出前 m 位的个数。 -/
def overlap (m : ℕ) (r out : Items n) : ℕ :=
  ((r.take m).filter (fun x => x ∈ out.take m)).length

def mean (p : ℝ) (m : ℕ) (r : Items n) : Tree n → ℝ
  | .leaf out => overlap m r out
  | .ask i j y z =>
    if r.idxOf i ≤ r.idxOf j then (1-p) * mean p m r y + p * mean p m r z
    else p * mean p m r y + (1-p) * mean p m r z

def expected (p : ℝ) (m : ℕ) (a : Tree n) : ℝ :=
  (∑ r ∈ orders univ, mean p m r a) / (n.factorial : ℝ)

/-- 路径上的一次回答，附真实顺序为正、反时该回答的概率。 -/
structure Edge (n : ℕ) where
  i : Fin n
  j : Fin n
  u : ℝ
  v : ℝ

/-- x 是当前最小元素，s 是取走 x 后剩下的集合。 -/
def step (d : List (Edge n)) (x : Fin n) (s : Finset (Fin n)) : ℝ :=
  (d.map fun e => if e.i = x ∧ (e.j = x ∨ e.j ∈ s) then e.u
    else if e.j = x ∧ e.i ∈ s then e.v else 1).prod

/-- k 为集合大小。每条路径只需按子集存储总权重和加权命中数。 -/
def weight (d : List (Edge n)) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | k+1, s => ∑ x ∈ s, step d x (s.erase x) * weight d k (s.erase x)

def score (d : List (Edge n)) (t : Items n) : ℕ → ℕ → Finset (Fin n) → ℝ
  | 0, _, _ => 0
  | k+1, m, s => ∑ x ∈ s, step d x (s.erase x) *
      (score d t k (m-1) (s.erase x) +
       if 0 < m ∧ x ∈ t then weight d k (s.erase x) else 0)

def evaluate (p : ℝ) (m : ℕ) : Tree n → List (Edge n) → ℝ
  | .leaf out, d => score d (out.take m) n m univ
  | .ask i j y z, d =>
    evaluate p m y (⟨i,j,1-p,p⟩ :: d) + evaluate p m z (⟨i,j,p,1-p⟩ :: d)

def insertTree (x : Fin n) : Items n → (Items n → Tree n) → Tree n
  | [], f => f [x]
  | y :: ys, f => .ask x y (f (x :: y :: ys)) (insertTree x ys (fun l => f (y :: l)))

def build : Items n → (Items n → Tree n) → Tree n
  | [], f => f []
  | x :: xs, f => build xs (fun l => insertTree x l f)

def insertion (n : ℕ) := build (List.finRange n) Tree.leaf

/-- 最后一项给出插入排序首位正确率的闭式。若最小值在位置 i，
它必须在插入时胜出（末位无需插入），再抵挡左侧 i 次插入。 -/
theorem main :
    ∀ (n m : ℕ), m ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (∀ a : Tree n, Sorting a →
        expected p m a = evaluate p m a [] / (n.factorial : ℝ)) ∧
      Sorting (insertion n) ∧
      expected p m (insertion n) = evaluate p m (insertion n) [] / (n.factorial : ℝ) ∧
      (0 < n → expected p 1 (insertion n) =
        (∑ i : Fin n, (1-p) ^ min (i.val+1) (n-1)) / (n : ℝ)) := by
  sorry

end
end OMA.S_mo_226377_c2
