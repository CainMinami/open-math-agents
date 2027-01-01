import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Nothing meets all the conditions. For every prime factor r of n the hypothesis
`r * (r - 1) ∣ n / r - 1` gives `r * (r * (r - 1)) ≤ n ≤ 1200`, so r ≤ 10 (r = 11 would
need 11 * 11 * 10 = 1210 ≤ n). Since n is odd, every prime factor r is odd, so r is one of
3, 5, 7: at most 3 distinct prime factors, contradicting `4 ≤ n.primeFactors.card`. -/

theorem OMA.solution :
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h600 h1200 hcomp hsq hodd hcard hdiv hndiv hex
  have key : ∀ r ∈ n.primeFactors, r ≤ 10 := by
    intro r hr
    obtain ⟨hrp, hrdvd, _⟩ := (Nat.mem_primeFactors).1 hr
    have hrmul : n / r * r = n := Nat.div_mul_cancel hrdvd
    have hnr : 0 < n / r := by
      rcases Nat.eq_zero_or_pos (n / r) with h | h
      · rw [h, zero_mul] at hrmul
        omega
      · exact h
    have hd := hdiv r hr
    have hne1 : n / r - 1 ≠ 0 := by
      intro h0
      have h1 : n / r = 1 := by omega
      have hn : n = r := by
        rw [← hrmul, h1, one_mul]
      exact hcomp.2 (by rw [hn]; exact hrp)
    have hle : r * (r - 1) ≤ n / r - 1 := Nat.le_of_dvd (by omega) hd
    have hmul : r * (r * (r - 1)) ≤ n := by
      calc r * (r * (r - 1)) ≤ r * (n / r) := Nat.mul_le_mul_left r (by omega)
        _ = n / r * r := mul_comm r (n / r)
        _ = n := hrmul
    by_contra h
    push_neg at h
    have h1 : 10 ≤ r - 1 := by omega
    have h2 : 11 * (11 * 10) ≤ r * (r * (r - 1)) := Nat.mul_le_mul h (Nat.mul_le_mul h h1)
    have h3 : 11 * (11 * 10) = 1210 := by norm_num
    omega
  have hsub : n.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrp, hrdvd, _⟩ := (Nat.mem_primeFactors).1 hr
    have hr10 := key r hr
    have hrodd : Odd r := by
      have hrmul : n / r * r = n := Nat.div_mul_cancel hrdvd
      have hodd' : Odd (n / r * r) := by rw [hrmul]; exact hodd
      exact Nat.Odd.of_mul_right hodd'
    have h2 : 2 ≤ r := hrp.two_le
    interval_cases r
    · obtain ⟨k, hk⟩ := hrodd
      omega
    · simp
    · exact absurd hrp (by norm_num)
    · simp
    · exact absurd hrp (by norm_num)
    · simp
    · exact absurd hrp (by norm_num)
    · exact absurd hrp (by norm_num)
    · exact absurd hrp (by norm_num)
  have hcardle : n.primeFactors.card ≤ 3 := by
    calc n.primeFactors.card ≤ ({3, 5, 7} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 3 := by decide
  omega
