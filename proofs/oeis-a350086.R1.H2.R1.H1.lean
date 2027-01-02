import OMAReductions.R_oeis_a350086_R1_H2_R1
import Mathlib

open OMA.S_oeis_a350086

theorem OMA.solution : OMA.R_oeis_a350086_R1_H2_R1.H1 := by
  intro N k hN hT hirr hk hkN hdvd hTk hTc hcof
  obtain ⟨m', hm, hm1, hmk, hq1, hqT⟩ := hcof
  obtain ⟨c, rfl⟩ := hdvd
  have hk0 : 0 < k := by omega
  have hc : (k * c) / k = c := Nat.mul_div_cancel_left c hk0
  rw [hc] at hTc ⊢
  obtain ⟨q, hq⟩ := hmk
  have hm0 : 0 < m' := by omega
  have hqk : k / m' = q := by rw [hq]; exact Nat.mul_div_cancel_left q hm0
  rw [hqk] at hq1 hqT
  have hc1 : 1 < c := by
    by_contra h
    have : c ≤ 1 := by omega
    interval_cases c <;> omega
  refine ⟨q, hq1, hqT, ?_, ?_⟩
  · intro hcq
    apply hirr
    refine ⟨c * q, m', ?_, hcq, hm1, hm, ?_⟩
    · nlinarith
    · rw [hq]; ring
  · rintro ⟨hdq, _⟩
    have hle := Nat.le_of_dvd (by omega) hdq
    rw [hq] at hle
    nlinarith
