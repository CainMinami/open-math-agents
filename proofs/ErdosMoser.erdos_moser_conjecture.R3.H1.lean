import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R3
import Mathlib

/-
Proof of `ErdosMoser.erdos_moser_conjecture.R3.H1` (Moser 1953 prime-factor-count obstruction).
Write `N = m - 1`, squarefree.
1. `m % 16 = 0`: all primes of `N` are odd. The Giuga-type congruence gives
   `N ≤ N * (∑ 1 / p) + 1`. Comparing `∑ (1 / p - 1 / 23)` with the same sum over the odd primes
   below 23 contradicts this, using `15 ≤ N` (at most 6 primes) or `3 ^ 7 ≤ N` (7 or 8 primes).
2. `m % 16 = 3`: `N % 16 = 2`, so `N = 2 * (product of at most two odd primes)`, and the
   divisibility conditions `p ∣ N / p + 1` leave only `N = 2, 6, 42`, all excluded.
-/

open Finset in
theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R3.H1 := by
  intro k m _ _ hm16 _ hsqf hsub hpf _
  generalize hN : m - 1 = N at hsqf hsub hpf
  have hprod := Nat.prod_primeFactors_of_squarefree hsqf
  have M := fun p (hp : p ∈ N.primeFactors) => Nat.mem_primeFactors.1 hp
  rcases hpf with ⟨h0, hc⟩ | ⟨h3, hc⟩
  · have hS : ∀ p ∈ N.primeFactors, p ≠ 2 := by
      rintro p hp rfl
      have := (M 2 hp).2.1
      omega
    have hpow : 3 ^ N.primeFactors.card ≤ N := (pow_card_le_prod _ _ 3 fun p hp => by
      have := (M p hp).1.two_le
      have := hS p hp
      omega).trans_eq hprod
    have hdvd := prod_primes_dvd (s := N.primeFactors) (∑ p ∈ N.primeFactors, N / p + 1)
      (fun q hq => (M q hq).1.prime) fun q hq => by
        rw [← add_sum_erase _ _ hq, add_right_comm]
        refine dvd_add (hsub q (M q hq).1 (M q hq).2.1).2 (dvd_sum fun p hp => ?_)
        rw [mem_erase] at hp
        exact ((Nat.coprime_primes (M q hq).1 (M p hp.2).1).2 hp.1.symm).dvd_of_dvd_mul_left
          (by rw [Nat.mul_div_cancel' (M p hp.2).2.1]; exact (M q hq).2.1)
    rw [hprod] at hdvd
    have h := (Nat.cast_le (α := ℚ)).2 (Nat.le_of_dvd (Nat.succ_pos _) hdvd)
    rw [Nat.cast_succ, Nat.cast_sum] at h
    replace h := h.trans (by gcongr; exact Nat.cast_div_le : _ ≤ ∑ p ∈ N.primeFactors, (N:ℚ) / p + 1)
    simp only [div_eq_mul_inv, ← mul_sum] at h
    have hs : ∑ p ∈ N.primeFactors, ((p:ℚ)⁻¹ - 23⁻¹) ≤
        ∑ p ∈ {3,5,7,11,13,17,19}, ((p:ℚ)⁻¹ - 23⁻¹) := by
      rw [← sum_inter_add_sum_sdiff _ {3,5,7,11,13,17,19}]
      refine (add_le_of_nonpos_right (sum_nonpos fun p hp => ?_)).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_right fun q hq _ => by fin_cases hq <;> norm_num)
      rw [mem_sdiff] at hp
      have : 23 ≤ p := by
        by_contra!
        have := (M p hp.1).1
        have := hS p hp.1
        interval_cases p <;> norm_num at *
      rw [sub_nonpos]
      gcongr
      exact_mod_cast this
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
    norm_num at hs
    generalize N.primeFactors.card = c at *
    rcases le_or_gt c 6 with h6 | h6
    · have : (c:ℚ) ≤ 6 := by exact_mod_cast h6
      have : (15:ℚ) ≤ N := by exact_mod_cast (by omega : 15 ≤ N)
      nlinarith
    · have : (c:ℚ) ≤ 8 := by exact_mod_cast hc
      have : (2187:ℚ) ≤ N := by exact_mod_cast (Nat.pow_le_pow_right three_pos h6).trans hpow
      nlinarith
  · have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, by omega, by omega⟩
    replace hprod := (mul_prod_erase _ (fun p => p) h2).trans hprod
    have D : ∀ p c, p.Prime → N = p * c → p ∣ c + 1 := fun p c hp e => by
      have := (hsub p hp ⟨c, e⟩).2
      rwa [e, Nat.mul_div_cancel_left _ hp.pos] at this
    have hT : ∀ p ∈ N.primeFactors.erase 2, p.Prime ∧ 2 < p := fun p hp => by
      rw [mem_erase] at hp
      have := (M p hp.2).1
      exact ⟨this, this.two_le.lt_of_ne' hp.1⟩
    have := card_erase_of_mem h2
    generalize N.primeFactors.erase 2 = T at *
    obtain h | h | h : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    · rw [card_eq_zero.1 h, prod_empty] at hprod
      omega
    · obtain ⟨q, rfl⟩ := card_eq_one.1 h
      rw [prod_singleton] at hprod
      have := Nat.le_of_dvd (by omega) (D q 2 (hT q (by simp)).1 (by omega))
      omega
    · obtain ⟨q, r, hqr, rfl⟩ := card_eq_two.1 h
      rw [prod_pair hqr] at hprod
      obtain ⟨hq, _⟩ := hT q (by simp)
      obtain ⟨hr, _⟩ := hT r (by simp)
      have a := D q (2 * r) hq (by linarith)
      have b := D r (2 * q) hr (by linarith)
      have := mul_dvd_mul a b
      rw [show (2 * r + 1) * (2 * q + 1) = 4 * (q * r) + (2 * q + 2 * r + 1) by ring,
        Nat.dvd_add_right (dvd_mul_left _ 4)] at this
      have := Nat.le_of_dvd (by omega) this
      have : q ≤ 7 := by nlinarith
      have : r ≤ 7 := by nlinarith
      interval_cases q <;> interval_cases r <;> omega
