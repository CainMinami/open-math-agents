-- corrects: mo-402357
import Mathlib

/-!
MathOverflow 402357，https://mathoverflow.net/questions/402357

原题询问能否用竖直平均恢复所列性质中的任意一条。这里同时恢复三条。
先用平均值的零极限刻画完全数，再证明素数幂处的极限实部至多为 −1。
若 n 在模 q = 3 或 4 下同余于 −1，则极限属于 qℕ − 2n 且不为零。
证明的关键是去掉 ζ(z−1) 的 p 处 Euler 因子，比较 n 和 np 处的竖直平均。
-/

namespace OMA.S_mo_402357_c2

open Filter Topology

noncomputable def A (z : ℂ) : ℂ :=
  riemannZeta z * riemannZeta (z - 1) - 2 * riemannZeta (z - 1)

noncomputable def verticalMean (s : ℂ) (n : ℕ) (T : ℝ) : ℂ :=
  (∫ t in -T..T, A (s + t * Complex.I) * (n : ℂ) ^ (s + t * Complex.I)) / (2 * T : ℂ)

theorem main :
    ∀ s : ℂ, 2 < s.re →
      (∀ n : ℕ, 0 < n →
        (Tendsto (verticalMean s n) atTop (𝓝 0) ↔ Nat.Perfect n)) ∧
      (∀ p k : ℕ, p.Prime →
        (∃ L : ℂ, Tendsto (verticalMean s (p ^ k)) atTop (𝓝 L) ∧ L.re ≤ -1) ∧
        ¬ Nat.Perfect (p ^ k)) ∧
      (∀ q n : ℕ, (q = 3 ∨ q = 4) → n ≡ q - 1 [MOD q] →
        (∃ a : ℕ, Tendsto (verticalMean s n) atTop (𝓝 ((q : ℂ) * a - 2 * n)) ∧
          (q : ℂ) * a - 2 * n ≠ 0) ∧ ¬ Nat.Perfect n) := by
  sorry

end OMA.S_mo_402357_c2
