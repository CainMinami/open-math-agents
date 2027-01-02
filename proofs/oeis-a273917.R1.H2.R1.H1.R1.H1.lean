import OMAReductions.R_oeis_a273917_R1_H2_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a273917_R1_H2_R1_H1_R1.H1 := by
  intro m hm hzero hone
  let χ (a : ℕ) : ℤ := if a%3 = 1 then 1 else if a%3 = 2 then -1 else 0
  have chi_mul (a b : ℕ) : χ (a*b) = χ a * χ b := by
    unfold χ
    rw [Nat.mul_mod]
    have ha := Nat.mod_lt a (by decide : 0 < 3)
    have hb := Nat.mod_lt b (by decide : 0 < 3)
    generalize a % 3 = i at *
    generalize b % 3 = j at *
    interval_cases i <;> interval_cases j <;> decide
  have chi_pow (p e : ℕ) : χ (p^e) = χ p ^ e := by
    induction e with
    | zero => norm_num [χ]
    | succ e ih => rw [pow_succ,chi_mul,ih,pow_succ]
  let F : ArithmeticFunction ℤ := ⟨χ,by rfl⟩
  let G := F * (↑zeta : ArithmeticFunction ℤ)
  have hf : F.IsMultiplicative := ⟨by rfl,fun {a b} _ => chi_mul a b⟩
  have hg : G.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have prod : (∑ i ∈ m.divisors, χ i) =
      ∏ p ∈ m.primeFactors, G (p ^ m.factorization p) := by
    change (∑ i ∈ m.divisors, F i) = _
    rw [← coe_mul_zeta_apply]
    exact IsMultiplicative.multiplicative_factorization G hg hm.ne'
  change (∑ i ∈ m.divisors, χ i) ≠ 0 at hzero
  change (∑ i ∈ m.divisors, χ i) ≠ 1 at hone
  rw [prod] at hzero hone
  have geom (p e : ℕ) (hp : Nat.Prime p) :
      G (p^e) = ∑ i ∈ range (e+1), χ p ^ i := by
    unfold G
    rw [coe_mul_zeta_apply,Nat.divisors_prime_pow hp,sum_map]
    exact sum_congr rfl (fun i _ => chi_pow p i)
  have even (p : ℕ) (hp : p ∈ m.primeFactors) (he : p%3=2) :
      Even (m.factorization p) := by
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    apply hzero
    apply prod_eq_zero hp
    rw [geom _ _ (Nat.mem_primeFactors.mp hp).1,show χ p = -1 by simp [χ,he]]
    have h := geom_sum_mul (-1:ℤ) (m.factorization p+1)
    rw [pow_succ,ho.neg_one_pow] at h
    linarith
  refine ⟨even,?_⟩
  by_contra! no
  apply hone
  refine prod_eq_one ?_
  intro p hp
  rw [geom _ _ (Nat.mem_primeFactors.mp hp).1]
  have h := geom_sum_mul (χ p) (m.factorization p+1)
  have ne := no p hp
  by_cases ht : p%3=2
  · rw [show χ p = -1 by simp [χ,ht]] at h ⊢
    rw [pow_succ,(even p hp ht).neg_one_pow] at h
    linarith
  · rw [show χ p = 0 by simp [χ,ne,ht]] at h ⊢
    rw [zero_pow (Nat.succ_ne_zero _)] at h
    linarith
