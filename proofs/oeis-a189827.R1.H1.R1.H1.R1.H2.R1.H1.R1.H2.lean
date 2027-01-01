import OMAReductions.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Local admissibility of the pair `s+1, 3^e*s+(3^e-2)`: at `l=2` take `s=0`; if `l ∣ 3^e-2` take `s=1` (then `l ∣ 2*(2*3^e-2)` would force `l=2` or `l=3`, both impossible); otherwise take `s=0`. -/
theorem OMA.solution : OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro e he l hl
  have h3e : 3 ≤ 3^e := by
    calc 3 = 3^1 := by norm_num
    _ ≤ 3^e := Nat.pow_le_pow_right (by norm_num) he
  by_cases hl2 : l = 2
  · subst hl2
    refine ⟨0, ?_⟩
    simp only [mul_zero, zero_add, one_mul]
    obtain ⟨k, hk⟩ : Odd (3^e) := Odd.pow (by decide)
    rintro ⟨a, ha⟩
    omega
  by_cases h : l ∣ 3^e - 2
  · refine ⟨1, ?_⟩
    intro hdvd
    have hprod : (1*1 + 1)*(3^e*1 + (3^e - 2)) = 2 * (2*3^e - 2) := by omega
    rw [hprod] at hdvd
    rcases (Nat.Prime.dvd_mul hl).mp hdvd with h2 | h2
    · exact hl2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hl.ne_one)
    · have h3 : l ∣ 3^e := by
        have := Nat.dvd_sub h2 h
        rwa [show (2*3^e - 2) - (3^e - 2) = 3^e by omega] at this
      have hl3 : l = 3 := by
        rcases (Nat.Prime.dvd_of_dvd_pow hl h3) with h'
        exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h' |>.resolve_left hl.ne_one
      subst hl3
      have h33 : 3 ∣ 3^e := dvd_pow_self 3 (by omega : e ≠ 0)
      have := Nat.dvd_sub h33 h
      rw [show 3^e - (3^e - 2) = 2 by omega] at this
      norm_num at this
  · exact ⟨0, by simpa using h⟩
