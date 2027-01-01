import OMAReductions.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Let q = m.minFac. Since m has exactly three prime factors (with multiplicity), all of them are
at least q, so q^3 ≤ m ≤ 1220, giving q ≤ 10 (as 11^3 = 1331). Also m < q^4 and 610 < m give
q^4 > 610, so q ≥ 5 (as 4^4 = 256). For prime q that leaves q = 5 or q = 7.
If q = 5 take (q, s) = (5, 3); if q = 7 take (7, 47). -/

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hm0 hm1 _hprime hlen hlt
  have hmne0 : m ≠ 0 := by omega
  have hmne1 : m ≠ 1 := by omega
  set q := m.minFac with hqdef
  have hqprime : q.Prime := by rw [hqdef]; exact Nat.minFac_prime hmne1
  have hqdvd : q ∣ m := by rw [hqdef]; exact Nat.minFac_dvd m
  obtain ⟨a, b, c, hl⟩ := List.length_eq_three.mp hlen
  have hprod : a * b * c = m := by
    have h := Nat.prod_primeFactorsList hmne0
    rw [hl] at h
    simpa [mul_assoc] using h
  have ha_mem : a ∈ m.primeFactorsList := by rw [hl]; simp
  have hb_mem : b ∈ m.primeFactorsList := by rw [hl]; simp
  have hc_mem : c ∈ m.primeFactorsList := by rw [hl]; simp
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
  have hc_p : c.Prime := Nat.prime_of_mem_primeFactorsList hc_mem
  have ha_d : a ∣ m := Nat.dvd_of_mem_primeFactorsList ha_mem
  have hb_d : b ∣ m := Nat.dvd_of_mem_primeFactorsList hb_mem
  have hc_d : c ∣ m := Nat.dvd_of_mem_primeFactorsList hc_mem
  have hqa : q ≤ a := by rw [hqdef]; exact Nat.minFac_le_of_dvd ha_p.two_le ha_d
  have hqb : q ≤ b := by rw [hqdef]; exact Nat.minFac_le_of_dvd hb_p.two_le hb_d
  have hqc : q ≤ c := by rw [hqdef]; exact Nat.minFac_le_of_dvd hc_p.two_le hc_d
  have hq3 : q ^ 3 ≤ m := by
    rw [← hprod]
    calc q ^ 3 = q * q * q := by ring
      _ ≤ a * b * c := by gcongr
  have hq_le10 : q ≤ 10 := by
    by_contra h
    push_neg at h
    have h1331 : 1331 ≤ q ^ 3 := by
      calc 1331 = (11 : ℕ) ^ 3 := by norm_num
        _ ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hq_ge5 : 5 ≤ q := by
    by_contra h
    push_neg at h
    have h256 : q ^ 4 ≤ 256 := by
      calc q ^ 4 ≤ (4 : ℕ) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 256 := by norm_num
    omega
  interval_cases q
  · exact ⟨5, 3, by norm_num, hqdvd, by norm_num, by omega, by norm_num, by norm_num⟩
  · exact absurd hqprime (by norm_num)
  · exact ⟨7, 47, by norm_num, hqdvd, by norm_num, by omega, by norm_num, by norm_num⟩
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
  · exact absurd hqprime (by norm_num)
