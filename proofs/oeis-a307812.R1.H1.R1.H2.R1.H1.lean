import OMAReductions.R_oeis_a307812_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a307812_R1_H1_R1_H2_R1.H1 := by
  intro t hlo hhi hex
  obtain ⟨n, hn, ht, hzero, hprod⟩ := hex
  have hhi_n : n ≤ 34 := by
    by_contra hlt
    have h35 : 35 ≤ n := by omega
    have hmul : 35 * 36 ≤ n * (n + 1) := Nat.mul_le_mul h35 (by omega)
    have hdiv : 35 * 36 / 2 ≤ n * (n + 1) / 2 := Nat.div_le_div_right hmul
    omega
  have hlo_n : 25 ≤ n := by
    by_contra hlt
    have h24 : n ≤ 24 := by omega
    have hmul : n * (n + 1) ≤ 24 * 25 := Nat.mul_le_mul h24 (by omega)
    have hdiv : n * (n + 1) / 2 ≤ 24 * 25 / 2 := Nat.div_le_div_right hmul
    omega
  interval_cases n
  · have ht' : t = 325 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 325).prod = 30 := by decide
    omega
  · have ht' : t = 351 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 351).prod = 15 := by decide
    omega
  · have ht' : t = 378 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 378).prod = 168 := by decide
    omega
  · have ht' : t = 406 := by rw [ht]
    rw [ht'] at hzero
    have : 0 ∈ Nat.digits 10 406 := by decide
    exact (hzero this).elim
  · have ht' : t = 435 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 435).prod = 60 := by decide
    omega
  · have ht' : t = 465 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 465).prod = 120 := by decide
    omega
  · have ht' : t = 496 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 496).prod = 216 := by decide
    omega
  · have ht' : t = 528 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 528).prod = 80 := by decide
    omega
  · have ht' : t = 561 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 561).prod = 30 := by decide
    omega
  · have ht' : t = 595 := by rw [ht]
    rw [ht'] at hprod
    have : (Nat.digits 10 595).prod = 225 := by decide
    omega
