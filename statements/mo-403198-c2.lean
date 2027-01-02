-- corrects: mo-403198
import Mathlib

/-!
# 好素数的自然密度

原题 https://mathoverflow.net/questions/403198

原作者 Emmanuel Guillemin 在评论中明确接受自然密度或相对密度的答案。
https://mathoverflow.net/questions/403198/primes-in-arithmetic-progression#comment1032422_403198

这里求好素数在正整数中的自然密度，即用区间 [1, N] 内好素数的个数除以 N。
如 GH from MO 在评论中指出，所有素数的自然密度已经为零。
以素数计数函数 π(N) 为分母的相对密度是另一个问题。
-/

namespace OMA.S_mo_403198_c2

open Filter Topology
open scoped Classical

def IsGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.log p ∧ (2 * k * p + 1).Prime

noncomputable def goodCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter IsGoodPrime).card

theorem main :
    Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_403198_c2
