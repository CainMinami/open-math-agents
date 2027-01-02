-- corrects: mo-498565
import Mathlib

/-!
# Extremal one-row extensions of Latin rectangles
https://mathoverflow.net/questions/498565

对任意 k < n，令 d = n - k。枚举每列和每个符号的度数都为 d 的可用位置矩阵，
用容斥公式计算每个矩阵的得分，即可得到所有可能的扩展数及其最大值和最小值。
该精确算法无需枚举拉丁矩形，但最坏情况下仍需指数时间。另给出无需枚举的统一界
d! ≤ E ≤ d! d^(n-d)，其中上界写成各步至多可选的符号数的乘积。
从恒等排列出发，两种贪心递推都保留所有并列最优选择。
-/

namespace OMA.S_mo_498565_c2
open Finset

abbrev Row (n : ℕ) := Equiv.Perm (Fin n)
abbrev Board (n : ℕ) := Fin n → Finset (Fin n)

variable {n : ℕ}

/-- 新行放在列表头部，符号和列均从零编号。 -/
def Fresh (L : List (Row n)) (p : Row n) : Prop :=
  ∀ q ∈ L, ∀ i, p i ≠ q i

def Latin (L : List (Row n)) : Prop :=
  L.Pairwise (fun p q => ∀ i, p i ≠ q i)

def extensions (L : List (Row n)) : ℕ :=
  (univ.filter fun p : Row n => ∀ q ∈ L, ∀ i, p i ≠ q i).card

def Better (high : Bool) (a b : ℕ) : Prop :=
  if high then b ≤ a else a ≤ b

/-- 从恒等排列出发，每次使下一行的选择数最大或最小。 -/
inductive Greedy (high : Bool) : List (Row n) → Prop
  | start : Greedy high [1]
  | step {L : List (Row n)} {p : Row n} (prev : Greedy high L) (ok : Fresh L p)
      (opt : ∀ q, Fresh L q → Better high (extensions (p :: L)) (extensions (q :: L))) :
      Greedy high (p :: L)

/-- 对未使用的符号做容斥，计算用遍所有符号的赋值数。 -/
def score (B : Board n) : ℕ :=
  (∑ T ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ T.card * ∏ i, ((B i \ T).card : ℤ)).toNat

def boards (n d : ℕ) : Finset (Board n) :=
  (Fintype.piFinset fun _ : Fin n => (univ : Finset (Fin n)).powersetCard d).filter
    fun B => ∀ j, (univ.filter fun i => j ∈ B i).card = d

/-- 从 B 中删去任一完全包含在其中的度数为一的矩阵。 -/
def children (B : Board n) : Finset (Board n) :=
  ((boards n 1).filter fun D => ∀ i, D i ⊆ B i).image fun D i => B i \ D i

def winners (high : Bool) (B : Board n) : Finset (Board n) :=
  (children B).filter fun C => ∀ D ∈ children B,
    if high then score D ≤ score C else score C ≤ score D

def frontier (n : ℕ) (high : Bool) : ℕ → Finset (Board n)
  | 0 => {fun i => univ.erase i}
  | t+1 => (frontier n high t).biUnion (winners high)

/-- 计算得到的集合恰好是实际可达的计数集合，且两个极值均可取到。 -/
def Answers (actual : Set ℕ) (values : Finset ℕ) : Prop :=
  ∃ h : values.Nonempty, actual = ↑values ∧
    IsLeast actual (values.min' h) ∧ IsGreatest actual (values.max' h)

theorem main :
    ∀ n k : ℕ, k < n →
      Answers {m | ∃ L : List (Row n), L.length = k ∧ Latin L ∧ extensions L = m}
        ((boards n (n-k)).image score) ∧
      (∀ L : List (Row n), L.length = k → Latin L →
        (n-k).factorial ≤ extensions L ∧
        extensions L ≤ ∏ r ∈ range n, min (n-k) (r+1)) ∧
      (0 < k → ∀ high : Bool,
        Answers {m | ∃ L : List (Row n), L.length = k ∧ Latin L ∧
          Greedy high L ∧ extensions L = m}
          ((frontier n high (k-1)).image score)) := by
  sorry

end OMA.S_mo_498565_c2
