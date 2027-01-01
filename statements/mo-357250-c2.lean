-- corrects: mo-357250
import Mathlib

/-!
# 环形比特串的三位翻转等价类
https://mathoverflow.net/questions/357250

固定位置编号。每轮枚举已知配置的所有合法翻转，集合不再增长时立即停止。
返回的有限集既列出整个等价类，也是判定等价的完整不变量。
-/

namespace OMA.S_mo_357250_c2

abbrev Circle (n : ℕ) := ZMod n → Bool

variable {n : ℕ} [NeZero n]

def Flip (A B : Circle n) : Prop :=
  ∃ i : ZMod n, A i = A (i + 1) ∧ A (i + 1) = A (i + 2) ∧
    ∀ j : ZMod n, B j = if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j

def neighbors (A : Circle n) : Finset (Circle n) :=
  (Finset.univ.filter fun i : ZMod n =>
    A i = A (i + 1) ∧ A (i + 1) = A (i + 2)).image fun i j =>
      if j = i ∨ j = i + 1 ∨ j = i + 2 then !A j else A j

def expand (S : Finset (Circle n)) := S ∪ S.biUnion neighbors

def search : ℕ → Finset (Circle n) → Finset (Circle n)
  | 0, S => S
  | k + 1, S =>
    let T := expand S
    if T = S then S else search k T

def classOf (A : Circle n) := search (2 ^ n) {A}

theorem main : ∀ n : ℕ, [NeZero n] → 3 ≤ n → ∀ A B : Circle n,
    (B ∈ classOf A ↔ Relation.ReflTransGen Flip A B) ∧
    (classOf A = classOf B ↔ Relation.ReflTransGen Flip A B) := by sorry

end OMA.S_mo_357250_c2
