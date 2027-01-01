-- corrects: oeis-a284844
import Mathlib

/-!
Enrique Navarrete 的 A284844 与 R. J. Mathar 的猜想。
https://oeis.org/A284844 和 https://oeis.org/A055790

用排列的逆映射编码圆周上的排列。p i 是标签 i 的位置，标签从 0 开始。
位置加 1 按圆周取模，标签差 3 则在自然数中判断。
-/

namespace OMA.S_oeis_a284844_c2

def A055790 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => (n + 2) * A055790 (n + 1) + n * A055790 n

def avoids (n : ℕ) (p : Equiv.Perm (Fin (n + 3))) : Bool :=
  decide (∀ i j : Fin (n + 3), j.val = i.val + 3 → p j ≠ p i + 1)

abbrev Allowed (n : ℕ) := {p : Equiv.Perm (Fin (n + 3)) // avoids n p = true}

theorem main : ∀ n : ℕ, 1 ≤ n →
    Fintype.card (Allowed n) = (n + 3) * A055790 (n + 1) := by sorry

end OMA.S_oeis_a284844_c2
