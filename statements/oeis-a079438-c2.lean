-- corrects: oeis-a079438
import Mathlib

namespace OMA.S_oeis_a079438_c2

/-!
用有序森林表示删去根的平面树。每个 cons 对应一条边，
左分支为首棵树的子森林，右分支为其余兄弟。
A071661 是平面反射与二叉反射复合的平方。
同一大小的 Catalan 编号只是对这些森林的枚举。
-/
inductive Forest where
  | nil
  | cons (children siblings : Forest)
  deriving DecidableEq

namespace Forest

def edges : Forest → ℕ
  | .nil => 0
  | .cons x y => x.edges + y.edges + 1

def transpose : Forest → Forest
  | .nil => .nil
  | .cons x y => .cons y.transpose x.transpose

def reflectInto : Forest → Forest → Forest
  | .nil, acc => acc
  | .cons x y, acc => reflectInto y (.cons (reflectInto x .nil) acc)

def conjugate (t : Forest) := reflectInto t .nil

def donaghey (t : Forest) := t.transpose.conjugate

end Forest

def a (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    2 * ((n + 1) / 3 + if n ≥ 14 then (n - 10) / 4 + (n - 14) / 8 else 0)

def fixed (n : ℕ) : Set Forest :=
  {t | t.edges = n ∧ t.donaghey.donaghey = t}

theorem main : ∀ n : ℕ, (fixed n).encard = a n := by sorry

end OMA.S_oeis_a079438_c2
