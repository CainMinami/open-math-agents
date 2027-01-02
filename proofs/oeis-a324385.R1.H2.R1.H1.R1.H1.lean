import OMAReductions.R_oeis_a324385_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a324385 OMA.R_oeis_a324385_R1_H2_R1

private theorem dcPowD {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem sortedD {m p q : ℕ} (hm : IsHCN m) (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) : m.factorization q ≤ m.factorization p := by
  by_contra! h
  have hm0 : m ≠ 0 := by have := hm.1; omega
  let a := m.factorization p
  let b := m.factorization q
  have hab : a < b := h
  let u := ordCompl[p] m
  have em : p^a * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hu : 0 < u := Nat.ordCompl_pos p hm0
  have cp : p.Coprime u := Nat.coprime_ordCompl hp hm0
  have cpq := (Nat.coprime_primes hp hq).mpr hlt.ne
  have eu : u.factorization q = b := by
    have hn : ¬ q ∣ p^a := hq.coprime_iff_not_dvd.mp (cpq.symm.pow_right a)
    have he := congrArg (fun n : ℕ => n.factorization q) em
    rw [Nat.factorization_mul (pow_pos hp.pos a).ne' hu.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at he
    exact he
  let c := ordCompl[q] u
  have hc : 0 < c := Nat.ordCompl_pos q hu.ne'
  have ecu : q^b*c = u := by rw [← eu]; exact Nat.ordProj_mul_ordCompl_eq_self u q
  have hqc : q.Coprime c := Nat.coprime_ordCompl hq hu.ne'
  have hpc : p.Coprime c := cp.of_dvd_right (Nat.ordCompl_dvd u q)
  have hless : p^b * (q^a*c) < m := by
    rw [← em, ← ecu, ← mul_assoc, ← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ hc
    obtain ⟨k,hk⟩ : ∃ k, b = a+k := ⟨b-a,by omega⟩
    have elt := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
    have := Nat.mul_lt_mul_of_pos_left elt (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos a))
    rw [hk, pow_add, pow_add]
    nlinarith only [this]
  have hcount : (p^b * (q^a*c)).divisors.card = m.divisors.card := by
    rw [← em, ← ecu, (((cpq.pow_right a).mul_right hpc).pow_left b).card_divisors_mul,
      (((cpq.pow_right b).mul_right hpc).pow_left a).card_divisors_mul,
      (hqc.pow_left a).card_divisors_mul, (hqc.pow_left b).card_divisors_mul,
      dcPowD hp, dcPowD hp, dcPowD hq, dcPowD hq]
    ring
  exact (hm.2 _ (Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (pow_pos hq.pos _) hc)) hless).ne hcount

theorem OMA.solution : OMA.R_oeis_a324385_R1_H2_R1_H1_R1.H1 := by
  intro m hm p q hp hq hlt
  exact sortedD hm hp hq hlt
