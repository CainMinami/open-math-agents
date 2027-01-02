import OMAReductions.R_oeis_a353102_R1

/-!
For the class 1 modulo 12, pass to the smaller divisor in each pair.
In the fourth-root sieve this divisor is prime, and its residue
identifies which member of the pair was counted. Test divisibility
using exponent classes modulo p-1 and count the incidences by modulus.
-/

namespace OMA.R_oeis_a353102_R1_H1_R1

open Finset
open OMA.R_oeis_a353102_R1 (term_mod_twelve term_increasing)

def H1 : Prop :=
  ∀ n : ℕ, (n % 12 = 5 ∨ n % 12 = 7) → n < n.minFac ^ 4 →
    (n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card ≤
      (n.primeFactors.filter (fun p => p^2 < n ∧
        (p % 12 = 1 ∨ p % 12 = n % 12))).card

def H2 : Prop :=
  ∀ k p : ℕ, p.Prime → 3 < p →
    (p ∣ 2^k + 3^k + 6 ↔ p ∣ 2^(k % (p-1)) + 3^(k % (p-1)) + 6)

def H3 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ,
  let f := fun k : ℕ => 2^k + 3^k + 6
  let P := (Icc 4 (Nat.sqrt (f N))).filter Nat.Prime
  let R := fun p k : ℕ => 2^(k % (p-1)) + 3^(k % (p-1)) + 6
  let S := (Icc 2 N).filter fun k => ∀ p ∈ P, p ∣ R p k → f k < p^4
  let hit := fun p k : ℕ => p ∣ R p k ∧ p^2 < f k ∧
    (p % 12 = 1 ∨ p % 12 = f k % 12)
  2 * (∑ p ∈ P, (S.filter (hit p)).card) + B ≤ S.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a353102_R1.H1 := by
  intro pair periodic sieve B
  obtain ⟨N,hN⟩ := sieve B
  refine ⟨N, ?_⟩
  let f := fun k : ℕ => 2^k + 3^k + 6
  let P := (Icc 4 (Nat.sqrt (f N))).filter Nat.Prime
  let R := fun p k : ℕ => 2^(k % (p-1)) + 3^(k % (p-1)) + 6
  let S := (Icc 2 N).filter fun k => ∀ p ∈ P, p ∣ R p k → f k < p^4
  let hit := fun p k : ℕ => p ∣ R p k ∧ p^2 < f k ∧
    (p % 12 = 1 ∨ p % 12 = f k % 12)
  have hpP {p k : ℕ} (hk : k ∈ Icc 2 N) (hp : p.Prime) (hd : p ∣ f k)
      (hs : p^2 ≤ f k) : p ∈ P := by
    obtain ⟨hk2,hkN⟩ := mem_Icc.mp hk
    have ht : f k % 12 = 5 ∨ f k % 12 = 7 := term_mod_twelve _ hk2
    have h4 : 4 ≤ p := by
      have hp2 := hp.two_le
      by_contra! h
      interval_cases p <;> omega
    have hu : f k ≤ f N := term_increasing.monotone hkN
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h4, Nat.le_sqrt.mpr (by rw [← sq]; exact hs.trans hu)⟩, hp⟩
  have eq : (Icc 2 N).filter (fun k => f k < (f k).minFac^4) = S := by
    ext k
    simp only [S, mem_filter]
    refine and_congr_right fun hk => ⟨?_, ?_⟩
    · intro rough p hp hd
      obtain ⟨hi,hpr⟩ := mem_filter.mp hp
      have hdiv : p ∣ f k := (periodic k p hpr (mem_Icc.mp hi).1).mpr hd
      exact rough.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hpr.two_le hdiv) _)
    · intro h
      by_contra! hv
      have h1 : f k ≠ 1 := by
        have ht : f k % 12 = 5 ∨ f k % 12 = 7 := term_mod_twelve k (mem_Icc.mp hk).1
        omega
      have hp := Nat.minFac_prime h1
      have hd := Nat.minFac_dvd (f k)
      have hs := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4)).trans hv
      have hm := hpP hk hp hd hs
      exact (h _ hm ((periodic k _ hp (mem_Icc.mp (mem_filter.mp hm).1).1).mp hd)).not_ge hv
  have count (k : ℕ) (hk : k ∈ S) :
      ((f k).divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card ≤
        (P.filter fun p => hit p k).card := by
    rw [← eq] at hk
    obtain ⟨hi,hr⟩ := mem_filter.mp hk
    apply (pair (f k) (term_mod_twelve k (mem_Icc.mp hi).1) hr).trans
    apply card_le_card
    intro p h
    obtain ⟨hm,hs,ht⟩ := mem_filter.mp h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hP := hpP hi hp hd hs.le
    exact mem_filter.mpr ⟨hP, (periodic k p hp (mem_Icc.mp (mem_filter.mp hP).1).1).mp hd, hs, ht⟩
  have swap : (∑ k ∈ S, (P.filter fun p => hit p k).card) =
      ∑ p ∈ P, (S.filter (hit p)).card := by
    have toSum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp
    simp only [toSum]
    exact Finset.sum_comm
  change 2 * (∑ k ∈ (Icc 2 N).filter (fun k => f k < (f k).minFac^4),
    ((f k).divisors.filter (fun d => 1 < d ∧ d % 12 = 1)).card) + B ≤
      ((Icc 2 N).filter (fun k => f k < (f k).minFac^4)).card
  rw [eq]
  have hs := sum_le_sum count
  rw [swap] at hs
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) B).trans hN

end OMA.R_oeis_a353102_R1_H1_R1
