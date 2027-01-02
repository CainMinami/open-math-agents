import OMAReductions.R_oeis_a059455_R1_H1_R1
import Mathlib

/-!
An elementary lower bound for the local factors of three shifted forms.
Pair all possible primes in the classes 1 and 5 modulo 6.
-/

namespace Density59455
open Finset

lemma shrink {T U : Finset ℕ} (h : T ⊆ U) (hu : ∀ p ∈ U, 3 < p)
    (a b : ℕ) (he : a * (∏ p ∈ U, p) ≤ b * ∏ p ∈ U, (p-3)) :
    a * (∏ p ∈ T, p) ≤ b * ∏ p ∈ T, (p-3) := by
  have hp : 0 < ∏ p ∈ U \ T, p := prod_pos fun p h => by
    have := hu p (mem_sdiff.mp h).1
    omega
  have hle : (∏ p ∈ U \ T, (p-3)) ≤ ∏ p ∈ U \ T, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ a,prod_sdiff h]
  refine he.trans ?_
  rw [← prod_sdiff h (f := fun p => p-3),mul_left_comm _ b]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)

lemma pair (k : ℕ) (T : Finset ℕ) (ht : T ⊆ {6*k+7,6*k+11}) :
    (2*k+1) * (∏ p ∈ T, p) ≤ (2*(k+1)+1) * ∏ p ∈ T, (p-3) := by
  refine shrink ht (by intro p hp; simp at hp; omega) _ _ ?_
  rw [prod_pair (by omega : 6*k+7 ≠ 6*k+11),prod_pair (by omega : 6*k+7 ≠ 6*k+11)]
  rw [show 6*k+7-3 = 6*k+4 by omega,show 6*k+11-3 = 6*k+8 by omega]
  nlinarith

lemma wheel (k : ℕ) (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ 5 < p ∧ p ≤ 6*k+5) :
    (∏ p ∈ P, p) ≤ (2*k+1) * ∏ p ∈ P, (p-3) := by
  induction k generalizing P with
  | zero =>
    have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := h p hp; omega
    simp [he]
  | succ k ih =>
    let T := P.filter fun p => p ≤ 6*k+5
    let U := P.filter fun p => ¬ p ≤ 6*k+5
    have hT := ih T (fun p hp => by
      have hh := h p (mem_filter.mp hp).1
      exact ⟨hh.1,hh.2.1,(mem_filter.mp hp).2⟩)
    have hU : U ⊆ {6*k+7,6*k+11} := by
      intro p hp
      obtain ⟨hm,hs⟩ := mem_filter.mp hp
      obtain ⟨hp',hl,hu⟩ := h p hm
      have h2 := Nat.odd_iff.mp (hp'.odd_of_ne_two (by omega))
      have h3 : ¬ 3 ∣ p := fun hd =>
        (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp hd)
      simp only [mem_insert,mem_singleton]
      omega
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ 6*k+5),
      ← prod_filter_mul_prod_filter_not P (fun p => p ≤ 6*k+5) (fun p => p-3)]
    apply le_trans (Nat.mul_le_mul_right _ hT)
    rw [mul_right_comm (2*k+1),mul_left_comm (2*(k+1)+1),mul_comm _ (∏ p ∈ T, (p-3))]
    exact Nat.mul_le_mul_left _ (pair k U hU)


end Density59455

theorem OMA.solution : OMA.R_oeis_a059455_R1_H1_R1.H1 := by
  exact Density59455.wheel