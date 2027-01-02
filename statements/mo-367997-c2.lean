-- corrects: mo-367997
import Mathlib

/-!
# 素数计数函数递推的极限

原题 https://mathoverflow.net/questions/367997 问对每个固定的 i ≥ 2，
aᵢ(n)/n 是否收敛。极限值可以依赖于 i。
-/

namespace OMA.S_mo_367997_c2

/-- 当 i ≥ 2 时，初值为 n ≤ i 上的常数 1。 -/
def a (i n : ℕ) : ℕ :=
  if _h : n ≤ max i 1 then 1
  else a i (Nat.primeCounting n) + a i (n - Nat.primeCounting n)
termination_by n
decreasing_by
  all_goals
    have hlt : Nat.primeCounting n < n := by
      have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
        intro p hp
        rw [Nat.mem_primesLE] at hp
        exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
      have := Finset.card_le_card hs
      rw [Nat.primesLE_card_eq_primeCounting] at this
      simp at this
      omega
    have hpos : 0 < Nat.primeCounting n := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]
      omega
  · omega
  · omega

theorem main : ∀ i : ℕ, 2 ≤ i → ∃ c : ℝ,
    Filter.Tendsto (fun n : ℕ => (a i n : ℝ) / (n : ℝ)) Filter.atTop (nhds c) := by sorry

end OMA.S_mo_367997_c2
