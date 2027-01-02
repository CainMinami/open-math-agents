import OMAReductions.R_oeis_a373490_R2_H1_R1_H2_R1
import Mathlib

open Finset Nat
open OMA.S_oeis_a373490

theorem OMA.solution : OMA.R_oeis_a373490_R2_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hsq heven e he hodd _ _
  have he3 : 3 ≤ e := by
    rcases hodd with ⟨t, ht⟩
    omega
  have hpos : k ≠ 0 := by omega
  let s := k.primeFactors
  have hsne : s.Nonempty := (Nat.nonempty_primeFactors).2 (by omega)
  let p := s.max' hsne
  have hpmem : p ∈ s := Finset.max'_mem s hsne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpd : p ∣ k := (Nat.mem_primeFactors.mp hpmem).2.1
  have hcard : s.card ≤ 9 := by
    have hprod : ∏ q ∈ s, q = k := Nat.prod_primeFactors_of_squarefree hsq
    have htwo : 2 ^ s.card ≤ ∏ q ∈ s, q :=
      Finset.pow_card_le_prod s (fun q => q) 2 (fun q hq =>
        (Nat.prime_of_mem_primeFactors hq).two_le)
    by_contra hge
    have h10 : 10 ≤ s.card := by omega
    have h1024 : (2 : ℕ) ^ 10 = 1024 := by decide
    have : 1024 ≤ 2 ^ s.card := by
      rw [← h1024]
      exact Nat.pow_le_pow_right (by decide) h10
    have : 1024 ≤ k := this.trans (by simpa [hprod] using htwo)
    omega
  have hader : ader k ≤ 9 * k := by
    have hader_eq : ader k = ∑ q ∈ s, k / q := by
      simp only [ader]
      refine Finset.sum_congr rfl ?_
      intro q hq
      have hfac : k.factorization q = 1 :=
        Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq)
      simp [hfac]
    have hterm : ∀ q ∈ s, k / q ≤ k := fun q _ => Nat.div_le_self k q
    have hsum : ∑ q ∈ s, k / q ≤ ∑ q ∈ s, k := Finset.sum_le_sum hterm
    have hconst : ∑ q ∈ s, k = s.card * k := by simp
    have : ∑ q ∈ s, k / q ≤ s.card * k := by simpa [hconst] using hsum
    have : s.card * k ≤ 9 * k := Nat.mul_le_mul_right _ hcard
    omega
  by_cases h13 : 13 ≤ p
  · have hpfac : k.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hsq hp hpd
    have hterm : 2310 ≤ ∏ q ∈ (Finset.range p).filter Nat.Prime, q := by
      have hsub : (Finset.range 12).filter Nat.Prime ⊆ (Finset.range p).filter Nat.Prime := by
        intro q hq
        simp only [mem_filter, mem_range] at hq ⊢
        exact ⟨by omega, hq.2⟩
      have hprod : ∏ q ∈ (Finset.range 12).filter Nat.Prime, q = 2310 := by decide
      have hmono :
          ∏ q ∈ (Finset.range 12).filter Nat.Prime, q ≤
            ∏ q ∈ (Finset.range p).filter Nat.Prime, q :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun q hq _ => by
          have hqprime : q.Prime := (mem_filter.mp hq).2
          exact hqprime.one_lt.le)
      omega
    have hplog : 2310 ≤ plog k := by
      have hmem : p ∈ k.primeFactors := hpmem
      simp only [plog]
      have hsingle :
          k.factorization p * ∏ q ∈ (Finset.range p).filter Nat.Prime, q ≤
            ∑ r ∈ k.primeFactors,
              k.factorization r * ∏ q ∈ (Finset.range r).filter Nat.Prime, q := by
        refine Finset.single_le_sum
          (f := fun r =>
            k.factorization r * ∏ q ∈ (Finset.range r).filter Nat.Prime, q)
          (fun r hr => Nat.zero_le _) hmem
      rw [hpfac, one_mul] at hsingle
      exact hterm.trans hsingle
    have hader' : ader k ≤ 5436 := by
      have hk : k ≤ 604 := hhi
      have : 9 * k ≤ 9 * 604 := Nat.mul_le_mul_left 9 hk
      omega
    have hbig : 3 * 2310 ≤ e * plog k := by
      calc
        3 * 2310 ≤ 3 * plog k := Nat.mul_le_mul_left 3 hplog
        _ ≤ e * plog k := Nat.mul_le_mul_right _ he3
    omega
  · have hp11 : p ≤ 11 := by
      by_contra hgt
      have : p = 12 := by omega
      exact absurd hp (by simpa [this] using (by decide : ¬ Nat.Prime 12))
    have hfac_le : ∀ q ∈ s, q ≤ 11 := by
      intro q hq
      exact (Finset.le_max' s q hq).trans hp11
    have hsub : s ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro q hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq11 : q ≤ 11 := hfac_le q hq
      interval_cases q
      · exact absurd hqprime (by decide)
      · exact absurd hqprime (by decide)
      · simp
      · simp
      · exact absurd hqprime (by decide)
      · simp
      · exact absurd hqprime (by decide)
      · simp
      · exact absurd hqprime (by decide)
      · exact absurd hqprime (by decide)
      · exact absurd hqprime (by decide)
      · simp
    have hdiv : k ∣ 2310 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      have hprod : ∏ q ∈ s, q ∣ ∏ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), q :=
        Finset.prod_dvd_prod_of_subset s ({2, 3, 5, 7, 11} : Finset ℕ) (fun q => q) hsub
      simpa [show ∏ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), q = 2310 by decide] using hprod
    have hlist :
        ((2310).divisors.filter fun d => 302 < d ∧ d ≤ 604 ∧ Even d) =
          ({330, 462} : Finset ℕ) := by
      decide +kernel
    have hmem : k ∈ (2310).divisors.filter fun d => 302 < d ∧ d ≤ 604 ∧ Even d := by
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdiv, by decide⟩, hlo, hhi, heven⟩
    rw [hlist] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have had : ader 330 = 371 := by decide +kernel
      have hpl : plog 330 = 219 := by decide +kernel
      have hmul : 3 * 219 ≤ e * plog 330 := by
        rw [hpl]
        exact Nat.mul_le_mul_right 219 he3
      omega
    · have had : ader 462 = 493 := by decide +kernel
      have hpl : plog 462 = 243 := by decide +kernel
      have hmul : 3 * 243 ≤ e * plog 462 := by
        rw [hpl]
        exact Nat.mul_le_mul_right 243 he3
      omega
