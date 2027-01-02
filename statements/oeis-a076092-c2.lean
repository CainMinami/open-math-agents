-- corrects: oeis-a076092
import Mathlib

/-!
OEIS A076092、A076182、A006666。
一次修正 Collatz 迭代恰含一次除以 2 的操作。A006666 记录首次到达 1
的步数，永不到达时按原条目记为 -1。A076182 取其奇偶性。
A076092 按偶数步加 1、奇数步减 1 累加。

原条目将所有正整数都到达 1 归于 Collatz 猜想。这里逐点刻画偶数次
迭代收敛的充要条件，确定极限值，并在所需的有限区间上推导求和公式。
-/

namespace OMA.S_oeis_a076092_c2

open Filter Topology

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def reachesOne (n : ℕ) : Prop := ∃ m : ℕ, collatz^[m] n = 1

noncomputable def steps (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℕ, collatz^[m] n = 1 then (Nat.find h : ℤ) else -1

noncomputable def b (n : ℕ) : ℕ := (steps n % 2).toNat

noncomputable def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ b i

def evenOrbit (n k : ℕ) : ℕ := collatz^[2 * k] n

theorem main : ∀ n : ℕ, 0 < n →
    (reachesOne n ↔ ∃ L : ℕ, Tendsto (evenOrbit n) atTop (𝓝 L)) ∧
    (reachesOne n → Tendsto (evenOrbit n) atTop (𝓝 (b n + 1))) ∧
    ((∀ i ∈ Finset.Icc 1 n, reachesOne i) →
      a n = (n : ℤ) - 2 * ∑ i ∈ Finset.Icc 1 n,
        (((limUnder atTop (evenOrbit i) : ℕ) : ℤ) - 1)) := by sorry

end OMA.S_oeis_a076092_c2
