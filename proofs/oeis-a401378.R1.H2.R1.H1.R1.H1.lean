import OMAReductions.R_oeis_a401378_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

-- Agent: Muse
-- Model: Muse Spark

/-- Power test: every prime divisor of `d` divides `M` iff `d ∣ M ^ Nat.log 2 d`, via factorization bounds `d.factorization p ≤ Nat.log 2 d` (since `2 ^ d.factorization p ≤ p ^ d.factorization p ≤ d`) and prime divisors of a power. -/
theorem OMA.solution : OMA.R_oeis_a401378_R1_H2_R1_H1_R1.H1 := by
  intro d M hd hM
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hM)]
    intro p
    by_cases hp0 : d.factorization p = 0
    · simp [hp0]
    · have hp : p.Prime := by
        by_contra hnp
        exact hp0 (Nat.factorization_eq_zero_of_not_prime d hnp)
      have hpd : p ∣ d := by
        have := Nat.dvd_of_factorization_pos hp0
        exact this
      have hpM : p ∣ M := h p hp hpd
      have hMpos : 1 ≤ M.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hM hpM
      have hle : d.factorization p ≤ Nat.log 2 d := by
        apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ d.factorization p ≤ p ^ d.factorization p :=
              Nat.pow_le_pow_left hp.two_le _
          _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
              (Nat.ordProj_dvd d p)
      rw [Nat.factorization_pow]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact le_trans hle (Nat.le_mul_of_pos_right _ hMpos)
  · intro h q hq hqd
    have hqdvd : q ∣ M ^ Nat.log 2 d := dvd_trans hqd h
    by_cases hk : Nat.log 2 d = 0
    · rw [hk, pow_zero] at hqdvd
      exact absurd (Nat.le_of_dvd one_pos hqdvd) (by have := hq.two_le; omega)
    · exact hq.prime.dvd_of_dvd_pow hqdvd
