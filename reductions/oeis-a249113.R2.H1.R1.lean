import OMAReductions.R_oeis_a249113_R2
import Mathlib

/-!
A249113, first window estimate in #426036 by @MonMothma1ABY.
A union bound on the medium primes charges a removed value once for
each distinct divisor in the interval. Save one charge at every index
with at least two such divisors. This leaves a first moment estimate
and a lower bound for the number of overlaps, both on the first sieve.

Source https://oeis.org/A249113. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a249113_R2_H1_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ x : ℕ, B ≤ x → 4 ≤ x → n ≤ x^5 →
  let f (k : ℕ) := n + k * (k + 1) / 2
  let A := (Ioc 0 (x^5)).filter fun k : ℕ => x^2 < (f k).minFac
  let P := (Ioc (x^2) (x^4)).filter Nat.Prime
  4 * (∑ p ∈ P, (A.filter fun k => p ∣ f k).card) ≤ 3 * A.card

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ B : ℕ, ∃ x : ℕ, B ≤ x ∧ 4 ≤ x ∧ n ≤ x^5 ∧
  let f (k : ℕ) := n + k * (k + 1) / 2
  let A := (Ioc 0 (x^5)).filter fun k : ℕ => x^2 < (f k).minFac
  let P := (Ioc (x^2) (x^4)).filter Nat.Prime
  A.card + 30 ≤ 10 * (A.filter fun k => 2 ≤ (P.filter fun p => p ∣ f k).card).card

lemma count_hits (A P : Finset ℕ) (f : ℕ → ℕ) (t : ℕ)
    (cover : ∀ k ∈ A, (f k).minFac ≤ t → ∃ p ∈ P, p ∣ f k) :
    A.card + (A.filter fun k => 2 ≤ (P.filter fun p => p ∣ f k).card).card ≤
      (∑ p ∈ P, (A.filter fun k => p ∣ f k).card) +
        (A.filter fun k => t < (f k).minFac).card := by
  let c (k : ℕ) := (P.filter fun p => p ∣ f k).card
  have swap : (∑ p ∈ P, (A.filter fun k => p ∣ f k).card) = ∑ k ∈ A, c k := by
    calc
      _ = ∑ p ∈ P, ∑ k ∈ A, if p ∣ f k then 1 else (0 : ℕ) := by simp only [sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [c, sum_boole, Nat.cast_id]
  rw [swap]
  have point : ∀ k ∈ A, 1 + (if 2 ≤ c k then 1 else 0) ≤
      c k + (if t < (f k).minFac then 1 else 0) := by
    intro k hk
    by_cases h : t < (f k).minFac
    · rw [if_pos h]
      split <;> omega
    obtain ⟨p, hp, hd⟩ := cover k hk (le_of_not_gt h)
    have hc : 0 < c k := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩
    rw [if_neg h]
    split <;> omega
  have total := sum_le_sum point
  simp only [sum_add_distrib, sum_boole, Nat.cast_id] at total
  rw [show (∑ _k ∈ A, (1 : ℕ)) = A.card by simp] at total
  exact total

theorem main : H1 → H2 → OMA.R_oeis_a249113_R2.H1 := by
  intro upper overlap n hn
  obtain ⟨B, hB⟩ := upper n hn
  obtain ⟨x, hxb, hx, hn5, he⟩ := overlap n hn B
  refine ⟨x, hx, hn5, ?_⟩
  let f (k : ℕ) := n + k * (k + 1) / 2
  let A := (Ioc 0 (x^5)).filter fun k : ℕ => x^2 < (f k).minFac
  let P := (Ioc (x^2) (x^4)).filter Nat.Prime
  let S := (Ioc 0 (x^5)).filter fun k : ℕ => x^4 < (f k).minFac
  have cover : ∀ k ∈ A, (f k).minFac ≤ x^4 → ∃ p ∈ P, p ∣ f k := by
    intro k hk hu
    have hl := (mem_filter.mp hk).2
    have hne : f k ≠ 1 := by
      intro h
      rw [h, Nat.minFac_one] at hl
      have hx2 : x ≤ x^2 := by nlinarith
      omega
    exact ⟨(f k).minFac, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, Nat.minFac_prime hne⟩,
      Nat.minFac_dvd _⟩
  have hs : (A.filter fun k => x^4 < (f k).minFac).card ≤ S.card := by
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1, (mem_filter.mp hk).2⟩
  have hu : 4 * (∑ p ∈ P, (A.filter fun k => p ∣ f k).card) ≤ 3 * A.card :=
    hB x hxb hx hn5
  change A.card + 30 ≤ 10 * (A.filter fun k => 2 ≤ (P.filter fun p => p ∣ f k).card).card at he
  change A.card + 9 ≤ 3 * S.card
  have hcount := count_hits A P f (x^4) cover
  omega

end OMA.R_oeis_a249113_R2_H1_R1
