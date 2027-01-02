import OMAReductions.R_oeis_a260411_R1_H1_R1
import Mathlib

/-! A sieve by prime classes modulo eight for the shifted cube problem. -/

open OMA.R_oeis_a260411_R1

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a260411_R1_H1_R1.H2 := by
  intro P h1 hp hm m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h8 htest
    by_cases one : m = 1
    · exact one.symm ▸ h1
    by_cases prime : m.Prime
    · exact hp m prime h8
    have hm0 : m ≠ 0 := by omega
    rw [Nat.prime_def_le_sqrt] at prime
    push Not at prime
    obtain ⟨k,hk,hks,hkd⟩ := prime (by omega)
    clear prime
    obtain ⟨p,hp',hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hp2 : p^2 ≤ m := by
      rw [pow_two]
      exact Nat.le_sqrt.mp ((Nat.le_of_dvd (by omega) hpk).trans hks)
    have hpm := hpk.trans hkd
    have cls := htest p hp' hpm hp2
    obtain ⟨r,hr⟩ := hpm
    have hlt : r < m := by
      have hr0 : r ≠ 0 := fun h => by rw [h,mul_zero] at hr; exact hm0 hr
      nlinarith only [hr,hp'.two_le,Nat.pos_of_ne_zero hr0]
    have hr8 : r%8 = 1 ∨ r%8 = 3 := by
      rw [hr,Nat.mul_mod] at h8
      rcases cls with c|c <;> rw [c] at h8 <;> omega
    have hrtest : ∀ q : ℕ, q.Prime → q ∣ r → q^2 ≤ r → q%8 = 1 ∨ q%8 = 3 := by
      intro q hq hd hsz
      apply htest q hq _ (hsz.trans hlt.le)
      rw [hr]
      exact dvd_mul_of_dvd_right hd _
    rw [hr]
    exact hm p r (hp p hp' cls) (ih r hlt hr8 hrtest)
