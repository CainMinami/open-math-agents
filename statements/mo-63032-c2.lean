-- corrects: mo-63032
import Mathlib

/-!
https://mathoverflow.net/questions/63032

按较小坐标在前的约定计数，忽略符号和顺序。取 m = 1 得到引文中
两项均为正的计数，取 m = 0 则计入零坐标。右侧无需质因数分解，
至多检查 √(n/2) 的整数部分加一项，不主张比已知分解时的乘积公式更快。
-/

namespace OMA.S_mo_63032_c2

theorem main : ∀ n m : ℕ,
    Nat.card {p : ℕ × ℕ // m ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = n} =
      ∑ x ∈ Finset.Icc m (Nat.sqrt (n / 2)),
        if (Nat.sqrt (n - x ^ 2)) ^ 2 = n - x ^ 2 then 1 else 0 := by
  sorry

end OMA.S_mo_63032_c2
