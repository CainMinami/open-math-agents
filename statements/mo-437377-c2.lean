-- corrects: mo-437377
import Mathlib

/-!
# 幸运数的 Dirichlet 级数与精确计数
https://mathoverflow.net/questions/437377

取原帖具体提出的 ζ 型函数计数问题。用所有筛选轮次的交集定义幸运数。
沿 Re s = 2 作竖直平均，参数 t 从 0 到 1 对应高度从 0 到 T。
反演只需函数值与上界 N，无需预先知道哪些 m 是幸运数。
同时给出只用整数除法的有限筛计数公式。这里不主张有亚纯延拓或零点公式。
-/

namespace OMA.S_mo_437377_c2

open Complex Filter
open scoped Topology

/-- 位置从 0 起算。跳过每第 d 项后，位置 i 在旧表中的下标为 i + i / (d - 1)。 -/
def stage : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 1
  | k + 1, i => stage k (i + i / (stage k (k + 1) - 1))

def Lucky (m : ℕ) : Prop := ∀ k : ℕ, ∃ i : ℕ, stage k i = m

noncomputable section
open Classical in

def count (N : ℕ) : ℕ := ((Finset.Ico 1 N).filter Lucky).card

open Classical in
def weight (m : ℕ) : ℂ := if Lucky m then 1 else 0

/-- 从小于 N 的奇数个数出发，在每轮扣掉按位置筛去的项数。 -/
def remaining (N : ℕ) : ℕ → ℕ
  | 0 => N / 2
  | k + 1 => remaining N k - remaining N k / stage k (k + 1)

theorem main :
    Set.Infinite {m : ℕ | Lucky m} ∧
    (∀ N : ℕ, count N = remaining N N) ∧
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → LSeriesHasSum weight s (F s)) ∧
      AnalyticOnNhd ℂ F {s | 1 < s.re} ∧
      ∀ N : ℕ, Tendsto (fun T : ℝ =>
        ∑ m ∈ Finset.Ico 1 N, ∫ t in (0 : ℝ)..1,
          F (2 + T * (t : ℂ) * I) * (m : ℂ) ^ (2 + T * (t : ℂ) * I))
        atTop (𝓝 (count N : ℂ)) := by
  sorry

end
end OMA.S_mo_437377_c2
