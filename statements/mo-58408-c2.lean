-- corrects: mo-58408
import Mathlib

/-!
MathOverflow 58408. 对每个固定的正整数 k，给出恰有 k 个奇素数部件的
无序分拆数的渐近上界。允许重复部件。
-/

namespace OMA.S_mo_58408_c2

open Filter Asymptotics

noncomputable def oddPrimePartitions (n k : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter fun p =>
    p.parts.card = k ∧ ∀ q ∈ p.parts, Nat.Prime q ∧ Odd q

noncomputable def p (n k : ℕ) : ℕ := (oddPrimePartitions n k).card

theorem main : ∀ k : ℕ, 0 < k →
    (fun n : ℕ => (p n k : ℝ)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) / Real.log n) ^ (k - 1)) := by sorry

end OMA.S_mo_58408_c2
