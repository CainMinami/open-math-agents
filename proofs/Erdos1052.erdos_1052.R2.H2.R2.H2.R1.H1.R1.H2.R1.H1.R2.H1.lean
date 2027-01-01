import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R2

/-!
Unitary completion reconstruction: for b = 2^a * c with c odd and a >= 5, and a set S of
primes not dividing b satisfying sigma*(b) * prod_{p in S} (1 + p) = 2 * b * prod_{p in S} p,
the number N = b * prod_{p in S} p is unitary perfect.
The primes of N are b.primeFactors plus S (disjoint), the factorization of N is that of b
away from S and 1 on S, so the unitary divisor sum of N (the product of 1 + q^e over the
prime powers of N) equals sigma*(b) * prod_{p in S} (1 + p) = 2 * N.
-/

open scoped Classical

namespace Aux

open OMA.R_Erdos1052_erdos_1052_R2

private theorem aux (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hEq : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    Erdos1052.IsUnitaryPerfect ((2 ^ a * c) * ∏ p ∈ S, p) ∧
      ((2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a ∧
      (∀ p ∈ S, ((2 ^ a * c) * ∏ p ∈ S, p).factorization p = 1) := by
  have hc0 : 0 < c := by rcases hc with ⟨k, hk⟩; omega
  have hb0 : 0 < 2 ^ a * c := Nat.mul_pos (pow_pos (by norm_num) a) hc0
  have hbne : 2 ^ a * c ≠ 0 := hb0.ne'
  have hT0 : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hTne : ∏ p ∈ S, p ≠ 0 := hT0.ne'
  have hPrimeS : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hNdvd : ∀ p ∈ S, ¬ p ∣ 2 ^ a * c := fun p hp => (hS p hp).2
  -- factorization of the squarefree product over S
  have hfacT : ∀ q : ℕ, (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
    intro q
    have hsum : (∏ p ∈ S, p).factorization q = ∑ p ∈ S, p.factorization q :=
      Nat.factorization_prod_apply (g := fun p => p) (fun p hp => (hPrimeS p hp).ne_zero)
    rw [hsum]
    have hcongr : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := by
      intro p hp
      rw [(hPrimeS p hp).factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hcongr]
    rw [Finset.sum_ite_eq']
  have hTpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hPrimeS
  -- the primes of S do not divide b
  have hcop : Nat.Coprime (2 ^ a * c) (∏ p ∈ S, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    rw [Nat.coprime_comm]
    exact (hPrimeS p hp).coprime_iff_not_dvd.mpr (hNdvd p hp)
  set N : ℕ := (2 ^ a * c) * ∏ p ∈ S, p with hNdef
  have hNne : N ≠ 0 := mul_ne_zero hbne hTne
  have hfacN : ∀ q : ℕ, N.factorization q = (2 ^ a * c).factorization q + (if q ∈ S then 1 else 0) := by
    intro q
    rw [hNdef, Nat.factorization_mul hbne hTne, Finsupp.add_apply, hfacT q]
  have hpfN : N.primeFactors = (2 ^ a * c).primeFactors ∪ S := by
    ext q
    rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors, hNdef]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact Or.inl ⟨hp, h, hbne⟩
      · exact Or.inr (hTpf ▸ Nat.mem_primeFactors.mpr ⟨hp, h, hTne⟩)
    · rintro (⟨hp, hdvd, -⟩ | hq)
      · exact ⟨hp, dvd_mul_of_dvd_left hdvd _, mul_ne_zero hbne hTne⟩
      · exact ⟨(hPrimeS q hq), dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _,
          mul_ne_zero hbne hTne⟩
  have hdisj : Disjoint (2 ^ a * c).primeFactors S :=
    Finset.disjoint_left.mpr fun q hq hqS => hNdvd q hqS (Nat.dvd_of_mem_primeFactors hq)
  have hprod : ∏ q ∈ N.primeFactors, (1 + q ^ N.factorization q)
      = (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q))
        * (∏ p ∈ S, (1 + p)) := by
    rw [hpfN, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun q hq => ?_
      have hqS : q ∉ S := fun h => Finset.disjoint_left.mp hdisj hq h
      rw [hfacN q, if_neg hqS, add_zero]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfacN p, if_pos hp, Nat.factorization_eq_zero_of_not_dvd (hNdvd p hp), zero_add, pow_one]
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (N / d)) N.divisors, d = 2 * N := by
    rw [sum_udiv_eq_prod hNne, hprod, hEq, hNdef]
    ring
  have hproper : (∑ i ∈ Erdos1052.properUnitaryDivisors N, i) = N := by
    have h := sum_udiv_eq_sum_proper_add (n := N) hNne
    omega
  have h2dvd : (2 : ℕ) ∣ 2 ^ a * c := by
    have h2a : (2 : ℕ) ∣ 2 ^ a := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]
      exact dvd_mul_left 2 (2 ^ k)
    exact dvd_mul_of_dvd_left h2a c
  have h2notS : (2 : ℕ) ∉ S := fun h => hNdvd 2 h h2dvd
  have hb2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hc0.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
    have hc2 : c.factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      intro h
      rcases hc with ⟨k, hk⟩
      omega
    rw [hc2, add_zero]
  refine ⟨⟨hproper, Nat.pos_of_ne_zero hNne⟩, ?_, ?_⟩
  · rw [hfacN 2, if_neg h2notS, add_zero, hb2]
  · intro p hp
    rw [hfacN p, if_pos hp, Nat.factorization_eq_zero_of_not_dvd (hNdvd p hp), zero_add]

end Aux

open Aux in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro c a S hc ha hS hEq
  exact aux c a S hc ha hS hEq
