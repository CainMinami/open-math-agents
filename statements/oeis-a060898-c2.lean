-- corrects: oeis-a060898
import Mathlib

/-!
# OEIS A060898 的全长度公式

https://oeis.org/A060898 问能否类比 https://oeis.org/A060900 的 Gessel 猜式。
该猜式分别在奇偶步用一次分式描述相邻项的比值。这里证明甚至奇数步
也不允许这种比值，并给出另一种显式公式，取一个二项式矩阵的行列式。
矩阵只用边界上的入边及剩余步数作指标，无需求解格点递推。
-/

namespace OMA.S_oeis_a060898_c2

abbrev Point := ℤ × ℤ

abbrev bad (p : Point) : Prop := 0 < p.1 ∧ p.2 < 0

/-- 从 p 出发，每步走向一个非禁区邻点，终点不限。 -/
def walks : ℕ → Point → ℕ
  | 0, _ => 1
  | k + 1, (x, y) =>
    (if bad (x+1,y) then 0 else walks k (x+1,y)) +
    (if bad (x-1,y) then 0 else walks k (x-1,y)) +
    (if bad (x,y+1) then 0 else walks k (x,y+1)) +
    (if bad (x,y-1) then 0 else walks k (x,y-1))

def a (n : ℕ) : ℕ := walks n (0,0)

/-- 正负一步在 k 步后产生位移 d 的二项式因子。 -/
def bin (k : ℕ) (d : ℤ) : ℤ :=
  if 0 ≤ (k : ℤ) + d ∧ ((k : ℤ) + d) % 2 = 0 then
    (k.choose (((k : ℤ) + d) / 2).toNat : ℤ)
  else 0

/-- 两个对角坐标上的符号可独立选取。 -/
def kernel (k : ℕ) (p q : Point) : ℤ :=
  bin k (q.1 - p.1 + (q.2 - p.2)) * bin k (q.1 - p.1 - (q.2 - p.2))

abbrev Edge (n : ℕ) := Bool × Fin n
abbrev Index (n : ℕ) := Fin (n+1) × Option (Edge n)

/-- 两条半轴上进入禁区的有向边的起点。 -/
def src {n : ℕ} (e : Edge n) : Point :=
  if e.1 then (0, -((e.2.val : ℤ)+1)) else ((e.2.val : ℤ)+1, 0)

/-- none 标记原点，some 标记相应入边的终点。 -/
def site {n : ℕ} : Option (Edge n) → Point
  | none => (0,0)
  | some e => if e.1 then (1, -((e.2.val : ℤ)+1)) else ((e.2.val : ℤ)+1, -1)

/-- k 步中指定一次入边，跨过该边后还剩 j.1 步。 -/
def entry {n : ℕ} (k : ℕ) (p : Point) (j : Index n) : ℤ :=
  match j.2 with
  | none => 0
  | some e => if j.1.val < k then kernel (k - 1 - j.1.val) p (src e) else 0

def boundary (n : ℕ) : Matrix (Index n) (Index n) ℤ :=
  1 + Matrix.of fun i j => entry i.1.val (site i.2) j

noncomputable def formula (n : ℕ) : ℤ :=
  ((boundary n).updateCol (Fin.last n, none) (fun i => (4 : ℤ) ^ i.1.val)).det

theorem main :
    (∀ n : ℕ, (a n : ℤ) = formula n) ∧
    (∀ u v r s : ℝ, (∀ m : ℕ,
      (r * m + s) * a (2*m+1) = (u * m + v) * a (2*m)) →
      u = 0 ∧ v = 0 ∧ r = 0 ∧ s = 0) := by sorry

end OMA.S_oeis_a060898_c2
