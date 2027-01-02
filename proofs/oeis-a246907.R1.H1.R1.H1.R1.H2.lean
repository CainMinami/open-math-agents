import OMAReductions.R_oeis_a246907_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction Finset OMA.R_oeis_a246907_R1_H1_R1

namespace OddCycleB2

lemma geomPair (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p^(2*(k+1))) = sigma 1 (p^(2*k)) + p^(2*k+1)*(1+p) := by
  rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,
    show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ _ (2*k+1),
    pow_succ p (2*k+1)]
  ring

lemma oneRem (p k : ℕ) (hp : p.Prime) (h : p%3=1) :
    sigma 1 (p^(2*k))%3 = (2*k+1)%3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [geomPair p k hp,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,h,one_pow,
      show (1+p)%3 = 2 by omega]
    omega

lemma twoRem (p k : ℕ) (hp : p.Prime) (h : p%3=2) :
    sigma 1 (p^(2*k))%3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [geomPair p k hp,Nat.add_mod,Nat.mul_mod,show (1+p)%3=0 by omega,mul_zero]
    omega

lemma selectPrime (s : ℕ) (hs : 0 < s) (nd : ¬3 ∣ s) (hd : 3 ∣ sigma 1 (s^2)) :
    ∃ p u t : ℕ, p.Prime ∧ p%3 = 1 ∧ u%3=1 ∧ p.Coprime t ∧
      s = p^u * t ∧ 3 ∣ sigma 1 (p^(2*u)) := by
  have mul := isMultiplicative_sigma (k:=1)
  rw [mul.multiplicative_factorization _ (by positivity : s^2 ≠ 0), Finsupp.prod] at hd
  obtain ⟨p,hp,dp⟩ := ((Nat.prime_iff.mp (by decide : Nat.Prime 3)).dvd_finsetProd_iff _).mp hd
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at dp
  have prime : p.Prime := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) (Nat.factorization_eq_zero_of_not_prime _ h)
  have dv : p ∣ s := prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  have hne : p%3 ≠ 0 := fun e => nd ((Nat.dvd_of_mod_eq_zero e).trans dv)
  have rem : p%3 = 1 := by
    have e := Nat.mod_eq_zero_of_dvd dp
    by_contra h
    rw [twoRem p _ prime (by omega)] at e
    contradiction
  have he := Nat.mod_eq_zero_of_dvd dp
  rw [oneRem p _ prime rem] at he
  refine ⟨p,s.factorization p,s / p^(s.factorization p),prime,rem,?_,
    Nat.coprime_ordCompl prime hs.ne',(Nat.ordProj_mul_ordCompl_eq_self s p).symm,dp⟩
  omega

end OddCycleB2

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R1_H1_R1.H2 :=
  OddCycleB2.selectPrime

