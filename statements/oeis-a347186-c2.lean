-- corrects: oeis-a347186
import Mathlib

/-!
# OEIS A347186 与 A280850 对所有正整数给出相同的 SRS 子区域

https://oeis.org/A347186  https://oeis.org/A280850  https://oeis.org/A280851

比较的是各阶梯的步数（SRS 子区域的面积），按从左到右排列并保留重数。
A347186 的立体体积不属于这条猜想。利用镜面对称，只扫描到中线。
-/

namespace OMA.S_oeis_a347186_c2

def tri (k : ℕ) := k * (k + 1) / 2

def lastLeg (n : ℕ) := Nat.findGreatest (fun k => tri k ≤ n) n

/-- 第一项按从上层到下层或从最近到最远保存尚未结束的对象。
第二项记录已结束的左侧对象（起点到中线的距离加一，大小），最新结束的在前。 -/
abbrev Scan (α : Type) := List α × List (ℕ × ℕ)

/-- 左侧及跨中线的子区域按起点排列。其余右侧子区域按左侧结束的逆序排列。 -/
def readRow (central sides : List (ℕ × ℕ)) : List ℕ :=
  ((central ++ sides).mergeSort (fun a b => decide (b.1 ≤ a.1))).map Prod.snd ++
    sides.map Prod.snd

/-! A347186 第一、二阶段。A335616 的第 k 个双阶梯在距中线 d 列处的
步位于自顶向下第 tri k + k*d 层。仅保留触及底层的阶梯。 -/
def steps (n k : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun d => tri k + k * d ≤ n

def diagram (n : ℕ) : ℕ → Option (Scan (Finset ℕ))
  | 0 => some ([], [])
  | k + 1 => do
    let (live, sides) ← diagram n k
    let s := steps n (k + 1)
    if ∃ d ∈ s, tri (k + 1) + (k + 1) * d = n then
      if (k + 1) % 2 = 1 then return (s :: live, sides)
      else
        match live with
        | [] => none
        | t :: ts => return (ts, (t.card, (t \ s).card) :: sides)
    else return (live, sides)

/-- 消去时删去最近的未截断奇阶梯中正对偶阶梯的列。每个未截断阶梯共用一个中间步。 -/
def geometric (n : ℕ) : Option (List ℕ) := do
  let (live, sides) ← diagram n (lastLeg n)
  return readRow (live.map fun t => (t.card, 2 * t.card - 1)) sides

/-! A196020 的第 k 列从第 tri k 行起每 k 行出现下一个奇数。 -/
def entry (n k : ℕ) : ℕ :=
  if k ∣ n - tri k then 2 * ((n - tri k) / k) + 1 else 0

/-- A280850 忽略零项，遇正偶位项即取最近未用的正奇位项。
两处均填半差，右侧副本在 readRow 中按偶位逆序读出。 -/
def pairing (n : ℕ) : ℕ → Option (Scan ℕ)
  | 0 => some ([], [])
  | k + 1 => do
    let (live, sides) ← pairing n k
    let y := entry n (k + 1)
    if y = 0 then return (live, sides)
    else if (k + 1) % 2 = 1 then return (y :: live, sides)
    else
      match live with
      | [] => none
      | x :: xs => return (xs, ((x + 1) / 2, (x - y) / 2) :: sides)

def numerical (n : ℕ) : Option (List ℕ) := do
  let (live, sides) ← pairing n (lastLeg n)
  return readRow (live.map fun x => ((x + 1) / 2, x)) sides

/-! 独立的 SRS 分层。A235791 给出第 k 段开始时到中线的剩余长度，
相邻之差就是 A237591 的段长。由 A249223 的除数公式（H. F. W. Höft，
https://oeis.org/A249223/a249223.pdf），第 k 段的宽度为 (k/2,k] 内的约数个数。
A237593 和 A262045 的另一半由镜像得到。 -/
def reach (n k : ℕ) : ℕ :=
  if tri k ≤ n then (n - tri k) / k + 1 else 0

def divCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divCount n k + if k + 1 ∣ n then 1 else 0

def width (n k : ℕ) := divCount n k - divCount n (k / 2)

/-- 每个单位层的连续段构成一个子区域（A279387）。宽度不足时结束上层，
新增层从零开始，所有覆盖本段的层都累加本段长度。 -/
def layers (n : ℕ) : ℕ → Scan ℕ
  | 0 => ([], [])
  | k + 1 =>
    let (runs, sides) := layers n k
    let w := width n (k + 1)
    let m := reach n (k + 1)
    let len := m - reach n (k + 2)
    let closed := (runs.take (runs.length - w)).map fun a => (a + m, a)
    let ongoing := List.replicate (w - runs.length) 0 ++ runs.drop (runs.length - w)
    (ongoing.map (· + len), closed ++ sides)

/-- A280851 按出现次序列出大小。跨中线的连续段只计算一次中线上的格子。 -/
def subparts (n : ℕ) : List ℕ :=
  let (runs, sides) := layers n (lastLeg n)
  readRow (runs.map fun a => (a, 2 * a - 1)) sides

theorem main : ∀ n : ℕ, 0 < n →
    geometric n = some (subparts n) ∧ numerical n = some (subparts n) := by sorry

end OMA.S_oeis_a347186_c2
