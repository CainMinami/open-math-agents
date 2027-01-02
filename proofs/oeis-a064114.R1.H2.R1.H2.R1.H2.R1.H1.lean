import OMAReductions.R_oeis_a064114_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @sashaMSU
open Finset

-- Compare the radical to the smallest five allowed primes. Each
-- missing small prime is replaced by a prime at least as large as 13.
private theorem radical_bound {n : ℕ} (hn : 0 < n) (h5 : ¬ 5 ∣ n)
    (hc : 5 ≤ n.primeFactors.card) : 6006 ≤ n := by
  let B : Finset ℕ := {2,3,7,11,13}
  let S := n.primeFactors
  have hcard : (B \ S).card ≤ (S \ B).card := by
    have h := card_sdiff_add_card_inter B S
    have g := card_sdiff_add_card_inter S B
    rw [inter_comm] at g
    have : B.card = 5 := by decide
    change 5 ≤ S.card at hc
    omega
  have hsmall : ∀ p ∈ B, p ≤ 13 := by decide
  have hlarge (p : ℕ) (hp : p ∈ S \ B) : 13 ≤ p := by
    obtain ⟨h,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    by_contra! hlt
    have small : ∀ p : ℕ, p < 13 → p.Prime → p ∈ B ∨ p = 5 := by decide
    exact h5 (((small p hlt hpr).resolve_left hb) ▸ hd)
  calc
    6006 = ∏ p ∈ B, p := by decide
    _ = (∏ p ∈ B ∩ S, p) * ∏ p ∈ B \ S, p := (prod_inter_mul_prod_sdiff B S id).symm
    _ ≤ (∏ p ∈ B ∩ S, p) * ∏ p ∈ S \ B, p := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∏ _ ∈ B \ S, 13 := prod_le_prod (by intros; omega)
          (fun p hp => hsmall p (mem_sdiff.mp hp).1)
        _ ≤ ∏ _ ∈ S \ B, 13 := by
          rw [prod_const,prod_const]; exact Nat.pow_le_pow_right (by decide) hcard
        _ ≤ _ := prod_le_prod (by intros; omega) hlarge
    _ = ∏ p ∈ S, p := by rw [inter_comm]; exact prod_inter_mul_prod_sdiff S B id
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_oeis_a064114_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _ h5 _ _ _ hc
  have := radical_bound (by omega : 0 < n) h5 hc
  omega

