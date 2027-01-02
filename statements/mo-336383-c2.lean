-- corrects: mo-336383
import Mathlib

/-!
# 连续块和的最优覆盖

原题 https://mathoverflow.net/questions/336383 的作者在评论中说明取正整数项。
这里回答一般的算法和最优构造问题。没有限制全序列的和，也没有假设所有块和互异。
算法是精确的分支限界搜索，配合二分查找，不主张多项式复杂度或闭式公式。
-/

namespace OMA.S_mo_336383_c2

/-- 每个目标都是一个非空连续块的和。两侧允许为空。 -/
def Good (n : ℕ) (A : List ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ n →
    ∃ L B R : List ℕ, A = L ++ (B ++ R) ∧ B ≠ [] ∧ B.sum = m

def Witness (k n : ℕ) (A : List ℕ) : Prop :=
  A.length = k ∧ (∀ a ∈ A, 0 < a) ∧ Good n A

def Achievable (k n : ℕ) : Prop := ∃ A, Witness k n A

/-- 长度为 k 的序列中非空连续块的个数。 -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- 已知旧的非空前缀和 P，在左端添加 x 得到的新前缀和。只保留不超过 n 的和。 -/
def row (n x : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (insert x (P.image (x + ·))).filter (· ≤ n)

def below (t : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (· < t)

/-- 还需添加 r+1 项，M 是尚未覆盖的目标。试放 x 时，小于 x 的缺项只能由
余下 r 项内部的块覆盖。去掉新覆盖的目标后，跨界块至多贡献 r * Q.card 个值。
超过 n 的项只需试一个代表 n+1。返回值按添加次序排列。 -/
def search (n : ℕ) : ℕ → Finset ℕ → Finset ℕ → Option (List ℕ)
  | 0, _, M => if M = ∅ then some [] else none
  | r + 1, P, M =>
    (List.range (n + 1)).findSome? fun i =>
      let x := i + 1
      let Q := row n x P
      let N := M \ Q
      if (below x M).card ≤ tri r ∧ N.card ≤ tri r + r * Q.card then
        (search n r Q N).map (x :: ·)
      else none

/-- 固定长度与目标的构造算法。 -/
def build (k n : ℕ) : Option (List ℕ) :=
  (search n k ∅ (Finset.Icc 1 n)).map List.reverse

/-- 对可行性单调递减的参数二分，保留可行端点及对应的构造。 -/
def bisect (probe : ℕ → Option (List ℕ)) : ℕ → ℕ × List ℕ → ℕ → ℕ × List ℕ
  | 0, best, _ => best
  | fuel + 1, best, hi =>
    if best.1 < hi then
      let mid := (best.1 + hi + 1) / 2
      match probe mid with
      | some A => bisect probe fuel (mid, A) hi
      | none => bisect probe fuel best (mid - 1)
    else best

def longestRun (k : ℕ) : ℕ × List ℕ :=
  bisect (build k) (tri k) (0, List.replicate k 1) (tri k)

/-- 固定 n 时最大化相对全 1 序列节省的长度。 -/
def savings (n : ℕ) : ℕ × List ℕ :=
  bisect (fun d => build (n - d) n) n (0, List.replicate n 1) n

def f (n : ℕ) : ℕ := n - (savings n).1

def g (k : ℕ) : ℕ := (longestRun k).1

def optimal (k : ℕ) : List ℕ := (longestRun k).2

theorem main :
    (∀ k n, (build k n).isSome = true ↔ Achievable k n) ∧
    (∀ n, IsLeast {k | Achievable k n} (f n) ∧ Witness (f n) n (savings n).2) ∧
    (∀ k, IsGreatest {n | Achievable k n} (g k) ∧ Witness k (g k) (optimal k)) := by sorry

end OMA.S_mo_336383_c2
