-- corrects: oeis-a092468
import Mathlib

/-!
# OEIS A092468 的相邻项比值猜想

依据 https://oeis.org/A092468 的 PARI 程序和数表，采用 k ≤ j ≤ i，
前五项为 1, 1, 3, 24, 71。条目标题把顺序写反了，而 k 在阶乘中有特殊作用。
以下为 Václav Kotešovec 于 2021 年提出的极限，阶乘商按实数精确求值。
-/

namespace OMA.S_oeis_a092468_c2

open Filter Topology Real

def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1 + t.2.1 + t.2.2 = n)

noncomputable def weight (t : ℕ × ℕ × ℕ) : ℝ :=
  ((t.1 + t.2.1 + 3 * t.2.2).factorial : ℝ) /
    (t.1.factorial * t.2.1.factorial * (3 * t.2.2).factorial)

noncomputable def a (n : ℕ) : ℝ :=
  ∑ t ∈ (triples n).filter (fun t => t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1), weight t

noncomputable def L : ℝ :=
  (73 + 6 * √87) ^ (1 / 3 : ℝ) / 3 + 13 / (3 * (73 + 6 * √87) ^ (1 / 3 : ℝ)) + 7 / 3

theorem main : Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a092468_c2
