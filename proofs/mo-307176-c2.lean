import OMAStatements.S_mo_307176_c2
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_307176_c2.main := by
  intro n hn
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨p, hp, q, hq, hpq, hpd, hqd⟩ : ∃ p, p.Prime ∧ ∃ q, q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
      have hcard : 2 ≤ n.primeFactors.card := by
        rcases Nat.lt_or_ge n.primeFactors.card 2 with hlt | hge
        · interval_cases hcase : n.primeFactors.card
          · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hcase
            rcases hcase with rfl | rfl
            · omega
            · exact absurd rfl h1
          · rw [← isPrimePow_iff_card_primeFactors_eq_one] at hcase
            exact absurd hcase h2
        · exact hge
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < n.primeFactors.card by omega)
      exact ⟨p, Nat.prime_of_mem_primeFactors hp, q, Nat.prime_of_mem_primeFactors hq, hpq,
        Nat.dvd_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hq⟩
    have hk1 : 1 ≤ cardFactors n := by
      have : cardFactors n ≠ 0 := by
        rw [Ne, cardFactors_eq_zero_iff_eq_zero_or_one]
        omega
      omega
    have h2le : 2 ≤ OMA.S_mo_307176_c2.widthCyclic n 1 := by
      have hmem : ∀ r, r.Prime → r ∣ n → r ∈ n.divisors.filter fun d => cardFactors d = 1 := by
        intro r hr hrd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrd, by omega⟩,
          cardFactors_apply_prime hr⟩
      exact Finset.one_lt_card.mpr ⟨p, hmem p hp hpd, q, hmem q hq hqd, hpq⟩
    rw [h 1 hk1] at h2le
    omega
  · rintro (rfl | ⟨p, m, hp, hm, rfl⟩)
    · intro k hk
      simp only [cardFactors_one, Nat.le_zero] at hk
      subst hk
      unfold OMA.S_mo_307176_c2.widthCyclic
      rw [Nat.divisors_one]
      rw [show ((({1} : Finset ℕ)).filter fun d => cardFactors d = 0) = {1} by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, -⟩; rfl
        · rintro rfl; exact ⟨rfl, cardFactors_one⟩]
      simp
    · have hp' : p.Prime := hp.nat_prime
      intro k hk
      rw [cardFactors_apply_prime_pow hp'] at hk
      unfold OMA.S_mo_307176_c2.widthCyclic
      rw [Nat.divisors_prime_pow hp']
      rw [Finset.filter_map]
      rw [Finset.card_map]
      have : ((Finset.range (m + 1)).filter
          (fun i => cardFactors (p ^ i) = k)) = {k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          cardFactors_apply_prime_pow hp']
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · rintro rfl; exact ⟨by omega, rfl⟩
      simp only [Function.comp_def, Function.Embedding.coeFn_mk]
      rw [this]
      simp
