-- corrects: mo-160693
import Mathlib

namespace OMA.S_mo_160693_c2

open Polynomial

abbrev Sample (d : ℕ) := {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = d}

noncomputable def numRoots (K : Type) [Field K] [Algebra (ZMod 2) K]
    {d : ℕ} (p : Sample d) : ℕ := by
  classical
  exact (p.val.map (algebraMap (ZMod 2) K)).roots.toFinset.card

/-! 对每个正奇数次数，域的大小与次数之比可以任意大，同时最大不同根数
达到次数，且均匀抽取的多项式中至少一半有超过次数一半的不同根。 -/
theorem main : ∀ d : ℕ, Odd d → ∀ B : ℕ,
    ∃ (m : ℕ) (K : Type) (_ : Field K) (_ : Algebra (ZMod 2) K),
      0 < m ∧ Nat.card K = 2 ^ m ∧ B * d < 2 ^ m ∧
      IsGreatest (Set.range (numRoots K (d := d))) d ∧
      2 ^ d ≤ 2 * Nat.card {p : Sample d // d < 2 * numRoots K p} := by
  sorry

end OMA.S_mo_160693_c2
