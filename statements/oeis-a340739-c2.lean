-- corrects: oeis-a340739
import Mathlib

/-!
OEIS A340739 的出现性猜想（https://oeis.org/A340739）。
保留原条目调整后的编号和全部正整数目标值，仅问每个值是否至少出现一次。
-/

namespace OMA.S_oeis_a340739_c2

def f (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ (padicValNat 2 (3 * x + 1))

def x (n : ℕ) : ℕ := if n % 2 = 1 then 6 * n + 1 else 6 * n - 1

/-- 首次严格下降所需的步数。若从未下降，空集的下确界为 0。 -/
noncomputable def a (n : ℕ) : ℕ := sInf {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n}

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by sorry

end OMA.S_oeis_a340739_c2
