import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! # Two-square certificates after removing a square and a factor of two -/

open OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1

private lemma smallObstruction (m : ℕ) (hm : m%4 = 1)
    (bad : ¬∀ q ∈ m.primeFactors, q%4 = 3 → Even (padicValNat q m)) :
    ∃ q : ℕ, q.Prime ∧ q%4 = 3 ∧ q^2 < m ∧ q ∣ m ∧ ¬Even (padicValNat q m) := by
  have pair (q r : ℕ) (hl : q < r) (hq : q ∈ m.primeFactors)
      (hr : r ∈ m.primeFactors) : q^2 < m := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hp' := Nat.prime_of_mem_primeFactors hr
    have hc := (Nat.coprime_primes hp hp').mpr hl.ne
    have hqr := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hr)
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_left hl hp.pos).trans_le (Nat.le_of_dvd (by omega) hqr)
  obtain ⟨q,r,hne,⟨hq,hqr,hqe⟩,hr,hrr,hre⟩ := inert_pair m hm bad
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨q,Nat.prime_of_mem_primeFactors hq,hqr,pair q r h hq hr,Nat.dvd_of_mem_primeFactors hq,hqe⟩
  · exact ⟨r,Nat.prime_of_mem_primeFactors hr,hrr,pair r q h hr hq,Nat.dvd_of_mem_primeFactors hr,hre⟩

private lemma roughIsSum (m : ℕ) (hm : m%4=1)
    (hs : ∀ q : ℕ, q.Prime → q%4=3 → q^2 < m → ¬ q ∣ m) :
    ∃ x y : ℕ, m = x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  by_contra h
  obtain ⟨q,hp,hr,hl,hd,_⟩ := smallObstruction m hm h
  exact hs q hp hr hl hd

theorem OMA.solution : OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := roughIsSum
