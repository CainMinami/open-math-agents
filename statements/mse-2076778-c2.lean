-- corrects: mse-2076778
import Mathlib

/-!
# 连续边长正方形组成的平面铺砌拼片

原题 https://math.stackexchange.com/questions/2076778 给出了直到九阶的例子。
这里研究其存在性问题。要求同一块连通拼片的全等副本铺满平面，
每片恰含边长从 1 到 n 的正方形各一个。用整数点标记左下角在该点的
单位格，故每格恰被覆盖一次即给出整个平面的铺砌，允许共用边界。
我们证明可以只用平移和半周旋转。原帖另问的「基本解」计数没有指定等价关系。
-/

namespace OMA.S_mse_2076778_c2

/-- 第一项选出边长为 k.val + 1 的正方形，后两项为其内部的单位格坐标。 -/
abbrev Cell (n : ℕ) := Σ k : Fin n, Fin (k.val + 1) × Fin (k.val + 1)

def position {n : ℕ} (p : Fin n → ℤ × ℤ) (u : Cell n) : ℤ × ℤ :=
  ((p u.1).1 + u.2.1.val, (p u.1).2 + u.2.2.val)

/-- 两正方形沿正长度的边段相接。 -/
def touch {n : ℕ} (p : Fin n → ℤ × ℤ) (i j : Fin n) : Prop :=
  let x := (p i).1
  let y := (p i).2
  let X := (p j).1
  let Y := (p j).2
  let a : ℤ := i.val + 1
  let b : ℤ := j.val + 1
  ((x + a = X ∨ X + b = x) ∧ y < Y + b ∧ Y < y + a) ∨
  ((y + a = Y ∨ Y + b = y) ∧ x < X + b ∧ X < x + a)

/-- 对单位格的标号做半周旋转，旋转中心为 ((c₁+1)/2, (c₂+1)/2)。 -/
def oriented {n : ℕ} (p : Fin n → ℤ × ℤ) (c : ℤ × ℤ) (z : Bool × Cell n) : ℤ × ℤ :=
  if z.1 then c - position p z.2 else position p z.2

/-- 每个正方形都能沿共边链走到同一块。双射同时排除片内、片间重叠及空隙。 -/
def tiles (n : ℕ) : Prop :=
  ∃ (p : Fin n → ℤ × ℤ) (root : Fin n) (c : ℤ × ℤ) (t : ℤ × ℤ → ℤ × ℤ),
    (∀ i, Relation.ReflTransGen (touch p) i root) ∧
    Function.Bijective (fun z : (ℤ × ℤ) × (Bool × Cell n) =>
      t z.1 + oriented p c z.2)

theorem main : tiles 10 ∧ ∃ n > 10, tiles n := by sorry

end OMA.S_mse_2076778_c2
