import OMAReductions.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Test a factorial quotient at bounded primes using the digit sum identity. -/

open OMA.R_oeis_a140601_R1_H2_R1 (fixed_offset_iff)

private lemma sumBoundJ (p : ℕ) (hp : p.Prime) (x : ℕ) : (p.digits x).sum ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have ht := ih (x/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp.one_lt)
    rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hx),List.sum_cons]
    have := Nat.mul_le_mul_right (x/p) hp.one_lt.le
    have he := Nat.mod_add_div x p
    omega

theorem OMA.solution : OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro D r s u v hd
  have he (p : ℕ) (hp : p.Prime) (x : ℕ) :
      (p-1)*x.factorial.factorization p + (p.digits x).sum = x := by
    rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (sumBoundJ p hp x)]
  have iffP (p : ℕ) (hp : p.Prime) :
      (D*r.factorial*s.factorial).factorization p ≤ (u.factorial*v.factorial).factorization p ↔
      (p-1)*D.factorization p + r+s + (p.digits u).sum + (p.digits v).sum ≤
        u+v + (p.digits r).sum + (p.digits s).sum := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul hd.ne' (by positivity),Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply]
    have hpp : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
    rw [← Nat.mul_le_mul_left_iff hpp]
    simp only [mul_add]
    have hu := he p hp u
    have hv := he p hp v
    have hr := he p hp r
    have hs := he p hp s
    omega
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  constructor
  · exact fun h p _ hp => (iffP p hp).mp (h p)
  · intro h p
    by_cases hp : p.Prime
    · by_cases hl : p ≤ max D (max r s)
      · exact (iffP p hp).mpr (h p hl hp)
      have hn : ¬ p ∣ D*r.factorial*s.factorial := by
        rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_factorial,hp.dvd_factorial]
        have := Nat.not_dvd_of_pos_of_lt hd (show D < p by omega)
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
