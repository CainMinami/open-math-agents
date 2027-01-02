import OMAReductions.R_oeis_a014076_R1_H1_R1_H1_R1
import Mathlib

/-! Express the least-factor cutoff by an exact sieve product. -/

open Finset

namespace ShiftSieve

theorem sift : ∀ N : ℕ, 2 ≤ N →
    let P := (Ioc N (2*N)).filter Nat.Prime
    let S := (Icc 3 (2*N+2)).filter fun q => q.Prime ∧ q^4 ≤ 2*N+2
    (((Ioc N (2*N)).filter fun p => p.Prime ∧
      2*N+2 < (p+2).minFac^4).card : ℝ) =
      ∑ p ∈ P, ∏ q ∈ S, (1 - if q ∣ p+2 then (1:ℝ) else 0) := by
  intro N hN P S
  have heq : ((Ioc N (2*N)).filter fun p => p.Prime ∧ 2*N+2 < (p+2).minFac^4) =
      P.filter fun p => 2*N+2 < (p+2).minFac^4 := by
    simp only [P, filter_filter]
  rw [heq, ← sum_boole]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  split_ifs with h
  · symm
    refine prod_eq_one fun q hq => ?_
    obtain ⟨_, hqpr, hq4⟩ := mem_filter.mp hq
    have hn : ¬ q ∣ p+2 := by
      intro hd
      have hle := Nat.minFac_le_of_dvd hqpr.two_le hd
      exact h.not_ge ((Nat.pow_le_pow_left hle 4).trans hq4)
    rw [if_neg hn, sub_zero]
  · symm
    let q := (p+2).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ p+2 := Nat.minFac_dvd _
    have hq3 : 3 ≤ q := by
      have hodd := hpr.odd_of_ne_two (by omega)
      have hne : q ≠ 2 := by
        intro he
        rw [he] at hd
        obtain ⟨k,hk⟩ := hodd
        omega
      have := hq.two_le
      omega
    have hle := Nat.le_of_dvd (by omega : 0 < p+2) hd
    have hmem : q ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq3, by omega⟩, hq, le_of_not_gt h⟩
    exact prod_eq_zero hmem (by rw [if_pos hd, sub_self])

end ShiftSieve

theorem OMA.solution : OMA.R_oeis_a014076_R1_H1_R1_H1_R1.H1 := ShiftSieve.sift
