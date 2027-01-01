import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Express each multiplicity as the count of its prime power divisors. -/

namespace Power212
open Finset

def weight (p : ℕ) := if p = 2 then 1 else 2*((p.log2+1)/2)+1

def w (p : ℕ) := if p ≤ 10000 then weight p else 0

lemma reweight (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) :
    (l.map w).sum = ∑ p ∈ Nat.primesLE 10000, l.count p * weight p := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun q hq => hp q (List.mem_cons_of_mem p hq)), add_comm]
    simp only [List.count_cons, beq_iff_eq, Nat.add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
    have ht := hp p List.mem_cons_self
    simp [w, Nat.mem_primesLE, ht]

theorem by_powers {n : ℕ} (hl : 1 ≤ n) (hn : n ≤ 100000000) :
    (n.primeFactorsList.map w).sum =
      ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
        if p^(j+1) ∣ n then weight p else 0 := by
  rw [reweight _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp)]
  apply sum_congr rfl
  intro p hp
  have h := (Nat.mem_primesLE.mp hp)
  have hprime : Nat.Prime p := h.2
  rw [Nat.primeFactorsList_count_eq, ← sum_filter, sum_const, smul_eq_mul]
  have hb : n.factorization p ≤ 26 := by
    by_contra! hg
    have hdiv := (hprime.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr hg
    have := (Nat.pow_le_pow_left hprime.two_le 27).trans (Nat.le_of_dvd hl hdiv)
    omega
  have e : ((range 26).filter fun j => p^(j+1) ∣ n) = range (n.factorization p) := by
    ext j
    simp only [mem_filter, mem_range, hprime.pow_dvd_iff_le_factorization (by omega : n ≠ 0)]
    omega
  rw [e,card_range]

end Power212

theorem OMA.solution : OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hn hb
  exact Power212.by_powers hn hb
