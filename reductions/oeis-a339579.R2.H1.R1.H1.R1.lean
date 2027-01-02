import OMAReductions.R_oeis_a339579_R2_H1_R1
import Mathlib

/-!
A single surviving row of length L supplies L-k+1 distinct starts by
doubling. A uniform cutoff X works for the entire row up to X cubed.
The remaining inequality involves only unrestricted divisor counts
with signed Moebius weights, at one scale for arbitrarily long rows.
-/

namespace OMA.R_oeis_a339579_R2_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ (S : Finset ℕ) (D : ℕ) (P : ℕ → ℕ), D ≠ 0 →
    (∑ d ∈ D.divisors, μ d * ((S.filter fun n => d ∣ P n).card : ℤ)) =
    ((S.filter fun n => D.Coprime (P n)).card : ℤ)

def H2 : Prop :=
  ∀ n L X : ℕ, 4 ≤ n → n ≤ X^3/2^L →
    Nat.Coprime (∏ p ∈ (Icc 2 X).filter Nat.Prime, p) (∏ i ∈ range L, (n*2^i-1)) →
    ∀ i < L, n*2^i-1 < (n*2^i-1).minFac^3

def H3 : Prop :=
  ∀ n L k b : ℕ, 4 ≤ n → k+b ≤ L →
    (∀ i < L, n*2^i-1 < (n*2^i-1).minFac^3) →
    b < ((Icc 4 (n*2^b)).filter fun m =>
      ∀ i < k, m*2^i-1 < (m*2^i-1).minFac^3).card

def H4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ L X : ℕ, m ≤ L ∧
    let D := (∏ p ∈ (Icc 2 X).filter Nat.Prime, p)
    let S := Icc 4 (X^3/2^L)
    0 < ∑ d ∈ D.divisors, μ d *
      ((S.filter fun n => d ∣ (∏ i ∈ range L, (n*2^i-1))).card : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a339579_R2_H1_R1.H1 := by
  intro sieve rough shift pos k hk _even R b
  obtain ⟨L,X,len,total⟩ := pos (k+b) (by omega)
  let D := (∏ p ∈ (Icc 2 X).filter Nat.Prime, p)
  let P := fun n : ℕ => (∏ i ∈ range L, (n*2^i-1))
  let S := Icc 4 (X^3/2^L)
  have dn : D ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (mem_filter.mp hp).2.ne_zero
  have num : 0 < ((S.filter fun n => D.Coprime (P n)).card : ℤ) := by
    rw [← sieve S D P dn]
    exact total
  have cp : 0 < (S.filter fun n => D.Coprime (P n)).card := by exact_mod_cast num
  obtain ⟨n,hn⟩ := card_pos.mp cp
  obtain ⟨s,c⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp s
  exact ⟨n*2^b,shift n L k b lo len (rough n L X lo hi c)⟩

end OMA.R_oeis_a339579_R2_H1_R1_H1_R1
