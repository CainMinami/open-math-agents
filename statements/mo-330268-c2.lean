-- corrects: mo-330268
import Mathlib

/-!
来源 https://mathoverflow.net/questions/330268

固定 k ≥ 2。原题的模幂要求 d 为整数，因此只在 φ(n) = d^k 且 d > 1
的 n 中抽样，每个不超过 N 的合格 n 等可能。原帖没有指定概率分布。
“高概率”取成功率随 N 趋于无穷而趋于 1 的含义。
C 为任意正整数，涵盖大 O 中任意常数。固定 k 时 log_d n 有界，
所以用素数的数值或位数描述有界性给出相同的渐近问题。

第一部分给出有限域上的判据和不同不可约因子数。模幂条件只保证
乘法阶整除 d，因子数可能比 φ(n)/d 更多。
第二部分否定高概率猜测。对任意 k 和 C，在任意大的截点上仍有
至少 1/L 的合格 n 连模幂条件都无法满足。
-/

namespace OMA.S_mo_330268_c2

open Polynomial UniqueFactorizationMonoid

def Eligible (k n : ℕ) : Prop := ∃ d : ℕ, 1 < d ∧ n.totient = d ^ k

def Success (k C n : ℕ) : Prop :=
  ∃ d p : ℕ, 1 < d ∧ n.totient = d ^ k ∧ p.Prime ∧
    (p : ℝ) ≤ C * |Real.logb d n| ∧ p ^ d ≡ 1 [MOD n]

noncomputable def sample (k N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (Eligible k)

noncomputable def failures (k C N : ℕ) : Finset ℕ := by
  classical
  exact (sample k N).filter (fun n => ¬ Success k C n)

theorem main :
    (∀ (n p d : ℕ) [NeZero n] [Fact p.Prime] (h : p.Coprime n), 0 < d →
      let e := orderOf (ZMod.unitOfCoprime p h)
      let F := normalizedFactors (cyclotomic n (ZMod p))
      (∀ f ∈ F, f.natDegree = e) ∧
      F.toFinset.card = n.totient / e ∧
      (p ^ d ≡ 1 [MOD n] ↔ e ∣ d ∧ n.totient / d ≤ F.toFinset.card)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 0 < C →
      ∃ L : ℕ, 0 < L ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
        0 < (sample k N).card ∧ (sample k N).card ≤ L * (failures k C N).card) := by
  sorry

end OMA.S_mo_330268_c2
