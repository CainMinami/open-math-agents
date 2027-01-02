-- corrects: oeis-a306211
import Mathlib

/-!
OEIS A306211 · https://oeis.org/A306211
改编自 Nathan M. Nichols 的 Paper/Stack.lean
https://hexagonmath.org/src/2612.10019v1
Copyright © 2026 Nathan M. Nichols
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
本版将游程扫描与代际定义移入题面，截取值域证明并调整命名空间。
OEIS material is copyright The OEIS Foundation Inc. and its contributors.
Adapted OEIS material is shared under https://creativecommons.org/licenses/by-sa/4.0/
-/

namespace OMA.S_oeis_a306211_c2

abbrev Word := List Nat

/-- The unfinished run consists of k copies of a. -/
def scan (a k : Nat) : Word → Word
  | [] => [k]
  | b :: bs =>
    if b = a then scan a (k+1) bs else k :: scan b 1 bs

/-- Replace each maximal constant block by its length. -/
def R : Word → Word
  | [] => []
  | a :: as => scan a 1 as

/-- Generation zero is empty. Generation one is [1]. -/
def W : Nat → Word
  | 0 => []
  | 1 => [1]
  | n+2 => let x := W (n+1); x ++ R x

/-- 从第一代 [1] 开始，每代追加全部极大常值段的长度。
各代依次嵌套，其无限极限中出现的数恰好是 1 到 5。 -/
theorem main : ∀ z : ℕ, (∃ n : ℕ, z ∈ W n) ↔ 1 ≤ z ∧ z ≤ 5 := by sorry

end OMA.S_oeis_a306211_c2
