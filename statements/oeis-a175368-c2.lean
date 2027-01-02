-- corrects: oeis-a175368
import Mathlib

/-!
# OEIS A175368 的普通生成函数

原题见 https://oeis.org/A175368 （R. J. Mathar）。
第一部分为原条目的形式幂级数恒等式，正立方数从 (0 + 1)³ 开始。
第二部分进一步给出复变量生成函数的精确收敛域和函数值。
在单位圆内证明两个级数都可求和，在单位圆上和圆外排除通常部分和的收敛。
-/

namespace OMA.S_oeis_a175368_c2

open Filter
open scoped PowerSeries.WithPiTopology Topology

def pairWeight (p : ℤ × ℤ) : ℕ := p.1.natAbs ^ 3 + p.2.natAbs ^ 3

def weight (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ := pairWeight p.1 + pairWeight p.2

noncomputable def square (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- 指定区间内的有序整数四元组解集，n = 0 时包含原点。 -/
noncomputable def solutions (n : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (square n ×ˢ square n).filter fun p => weight p = n

noncomputable def a (n : ℕ) : ℕ := (solutions n).card

theorem main :
    (∃ T : PowerSeries ℚ,
      HasSum (fun j : ℕ => (PowerSeries.X : PowerSeries ℚ) ^ ((j + 1) ^ 3)) T ∧
      PowerSeries.mk (fun n => (a n : ℚ)) = (1 + 2 * T) ^ 4) ∧
    (∀ z : ℂ,
      (‖z‖ < 1 → ∃ s : ℂ, HasSum (fun j : ℕ => z ^ ((j + 1) ^ 3)) s ∧
        HasSum (fun n : ℕ => (a n : ℂ) * z ^ n) ((1 + 2 * s) ^ 4)) ∧
      (1 ≤ ‖z‖ → ¬ ∃ w : ℂ,
        Tendsto (fun N => ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n) atTop (𝓝 w))) := by sorry

end OMA.S_oeis_a175368_c2
