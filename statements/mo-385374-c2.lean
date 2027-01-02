-- corrects: mo-385374
import Mathlib

/-!
# 标准杨表的两种 comajor index
https://mathoverflow.net/questions/385374

用英文记法，行列均从零开始。分拆用按行列字典序列出的有限下闭格集表示。
标准杨表用依次装有 1 到 n 的格子列表表示。对每个形状预先规定一串
格子对。仅当两个格子的数字连续时交换它们。具体地，从最底行向上逐行选取分隔行 k。
依次遍历严格位于 k 下方的格子 b（从上到下、同行从左到右），对每个 b
依次遍历严格位于 k 上方的格子 a（从上到下、同行从右到左），对 (a,b)
执行上述交换。反向执行同一串操作即得逆映射。
-/

namespace OMA.S_mo_385374_c2

abbrev Cell := ℕ × ℕ

def north (a b : Cell) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def Shape (s : List Cell) : Prop :=
  s.Pairwise north ∧ ∀ x ∈ s, ∀ y : Cell, y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ s

/-- 先出现的格子在同行必须靠左，在同列不能紧挨在后出现格子的下方。
由下闭性和传递性，这就规定了每一列的顺序。 -/
def legal (a b : Cell) : Prop :=
  (a.1 = b.1 → a.2 < b.2) ∧ (a.2 = b.2 → a.1 ≠ b.1 + 1)

def SYT (s : List Cell) : Set (List Cell) :=
  {t | t.Perm s ∧ t.Pairwise legal}

/-- 相邻两项贡献的权重是第二项及其后缀的总长度。 -/
def comaj (d : Cell → Cell → Bool) : List Cell → ℕ
  | [] | [_] => 0
  | x :: y :: t => (if d x y then t.length + 1 else 0) + comaj d (y :: t)

def schur (a b : Cell) : Bool := decide (a.1 < b.1)
def natural (a b : Cell) : Bool := decide (b.1 < a.1)
def bStat (s : List Cell) : ℕ := (s.map Prod.fst).sum

def toggle (a b : Cell) : List Cell → List Cell
  | [] => []
  | [x] => [x]
  | x :: y :: t =>
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then y :: x :: t
    else x :: toggle a b (y :: t)

abbrev Moves := List (Cell × Cell)

def run (m : Moves) (t : List Cell) : List Cell :=
  m.foldl (fun u p => toggle p.1 p.2 u) t

/-- 依次让 B 的每一格从右向左越过 A。 -/
def cross (A B : List Cell) : Moves :=
  B.flatMap fun b => A.reverse.map fun a => (a,b)

/-- U 是已处理的上方各行，行序倒置。V 从第 k 行起，行序正常。
先递归处理更低各行，再让这些行越过 U，跳过第 k 行。 -/
def passes : ℕ → ℕ → List Cell → List Cell → Moves
  | 0, _, _, _ => []
  | f + 1, k, U, V =>
    let R := V.takeWhile (fun x => x.1 == k)
    let W := V.dropWhile (fun x => x.1 == k)
    passes f (k+1) (R ++ U) W ++ cross U W

def phi (s : List Cell) : List Cell → List Cell :=
  run (passes (s.toFinset.sup Prod.fst) 1
    (s.takeWhile fun x => x.1 == 0) (s.dropWhile fun x => x.1 == 0))

theorem main : ∀ s : List Cell, Shape s →
    Set.BijOn (phi s) (SYT s) (SYT s) ∧
    ∀ t ∈ SYT s, comaj natural (phi s t) + bStat s = comaj schur t := by
  sorry

end OMA.S_mo_385374_c2
