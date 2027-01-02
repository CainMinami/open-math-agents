-- corrects: mo-159643
import Mathlib

/-!
原题 https://mathoverflow.net/questions/159643 的一般对数界问题。
先固定项数和互异素数，再选择常数。用所有指数的共同上界 2^r
表示尺度，取最小的 r 即得关于最大指数的对数界（含常数项）。
允许某列指数全为零，以包含用 2 测量纯 3 幂之和的情形。
原题只需总和非零，未要求每个非空部分和非零。
-/

namespace OMA.S_mo_159643_c2

theorem main : ∀ (k m : ℕ) (p : Fin m → ℕ),
    (∀ j, (p j).Prime) → Function.Injective p →
    ∃ C : ℕ, ∀ (r : ℕ) (a : Fin k → Fin m → ℕ),
      (∀ i j, a i j ≤ 2 ^ r) →
      ∀ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) →
      let z : ℤ := ∑ i, e i * ∏ j, (p j : ℤ) ^ (a i j)
      z ≠ 0 → ∀ j, padicValNat (p j) z.natAbs ≤ C * (r + 1) := by sorry

end OMA.S_mo_159643_c2
