-- corrects: oeis-a087481
import Mathlib

/-!
OEIS A087481 的公式（https://oeis.org/A087481）。
按 https://oeis.org/A071642 的定义，用全系数为 1 的多项式在 GF(2)
上的不可约性刻画所需下标。A087481 从 n = 1 开始。
每个符号向量唯一指定一个首一多项式，依次给出常数项到 n - 1 次项的符号。
-/

namespace OMA.S_oeis_a087481_c2

open Polynomial

noncomputable def littlewood (n : ℕ) (s : Fin n → Bool) : ℤ[X] :=
  X ^ n + ∑ i : Fin n, C (if s i then 1 else -1 : ℤ) * X ^ i.val

noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {s : Fin n → Bool // Irreducible (littlewood n s)}

theorem main :
    ∀ n : ℕ, 0 < n →
      Irreducible (∑ i ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ i) →
      count n = 2 ^ n := by sorry

end OMA.S_oeis_a087481_c2
