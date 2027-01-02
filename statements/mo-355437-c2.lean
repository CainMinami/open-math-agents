-- corrects: mo-355437
import Mathlib

/-!
原题 https://mathoverflow.net/questions/355437
按 Montgomery 和 Soundararajan 的 Primes in short intervals 公式 (18)，
在 n = 1,...,N 上均匀取样，将原题的对数更正为 log(N/H)。

给定 ψ 增量的均值渐近式，可推出 π 增量的均值渐近式。对以全样本均值
为中心的普通方差，前缀与全样本的素数密度差异就足以使方差远超预测值。
最后一项在给定 ψ 方差渐近式时直接比较两种方差。这里不讨论减去随起点
变化的局部对数积分后的波动。
-/
namespace OMA.S_mo_355437_c2

open Filter Real Finset
open scoped Topology

noncomputable def psiInc (h i : ℕ) : ℝ :=
  Chebyshev.psi ↑(i + 1 + h) - Chebyshev.psi ↑(i + 1)

noncomputable def piInc (h i : ℕ) : ℝ :=
  (Nat.primeCounting (i + 1 + h) : ℝ) - Nat.primeCounting (i + 1)

noncomputable def avg (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range N, f i) / N

noncomputable def variance (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg N (fun i => (f i - avg N f)^2)

theorem main : ∀ (δ : ℝ), 0 < δ → ∀ H : ℕ → ℕ,
    (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ δ ≤ H N ∧ (H N : ℝ) ≤ (N : ℝ) ^ (1 - δ)) →
    Tendsto (fun N => avg N (psiInc (H N)) / H N) atTop (𝓝 1) →
    Tendsto (fun N => avg N (piInc (H N)) / ((H N : ℝ) / log N)) atTop (𝓝 1) ∧
    Tendsto (fun N => variance N (piInc (H N)) /
      ((H N : ℝ) * log (N / (H N : ℝ)) / (log N)^2)) atTop atTop ∧
    (Tendsto (fun N => variance N (psiInc (H N)) /
      ((H N : ℝ) * log (N / (H N : ℝ)))) atTop (𝓝 1) →
      Tendsto (fun N => variance N (piInc (H N)) /
        (variance N (psiInc (H N)) / (log N)^2)) atTop atTop) := by
  sorry

end OMA.S_mo_355437_c2
