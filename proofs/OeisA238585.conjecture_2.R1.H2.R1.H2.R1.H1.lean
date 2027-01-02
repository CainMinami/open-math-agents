import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

/-! Prime index conversion and a lower-bound sieve for a sum of two squares. -/

open Finset

private theorem rankD (q : ℕ) (hq : q.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting q - 1) = q := by
  have h : Nat.primeCounting q = Nat.count Nat.Prime q + 1 := by
    change Nat.count Nat.Prime (q+1) = _
    rw [Nat.count_succ,if_pos hq]
  rw [h,Nat.add_sub_cancel]
  exact Nat.nth_count hq

private theorem reindexD (n : ℕ) (hn : 44 < n) :
    let x := Nat.nth Nat.Prime (n-1) - 1
    10 ≤ x ∧ 44 < Nat.primeCounting (x+1) ∧ Even x ∧ (x+1).Prime ∧
    ∀ q : ℕ, 11 ≤ q → q ≤ x → q.Prime → (Nat.primeCounting q).Prime →
      ∃ p : ℕ, 5 ≤ p ∧ p < n ∧ p.Prime ∧ Nat.nth Nat.Prime (p-1) = q := by
  let x := Nat.nth Nat.Prime (n-1) - 1
  have hmono := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hp := Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime (n-1)
  have h11 : Nat.nth Nat.Prime 4 = 11 := by
    have hc : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← hc,Nat.nth_count (by decide : Nat.Prime 11)]
  have hlarge := hmono.monotone (show 4 ≤ n-1 by omega)
  rw [h11] at hlarge
  have he : x+1 = Nat.nth Nat.Prime (n-1) := by unfold x; omega
  have hx : 10 ≤ x := by omega
  have hp' : (x+1).Prime := by rwa [he]
  have hodd := hp'.eq_two_or_odd
  have heq := hmono.injective ((rankD (x+1) hp').trans he)
  have hxpc : 44 < Nat.primeCounting (x+1) := by omega
  have heven : Even x := Nat.even_iff.mpr (by omega)
  refine ⟨hx,hxpc,heven,hp',?_⟩
  intro q hq hqx hqp hcnt
  have hr := rankD q hqp
  have hlo := hmono.le_iff_le.mp (show Nat.nth Nat.Prime 4 ≤
      Nat.nth Nat.Prime (Nat.primeCounting q - 1) by rw [hr,h11]; exact hq)
  have hhi := hmono.lt_iff_lt.mp (show Nat.nth Nat.Prime (Nat.primeCounting q - 1) <
      Nat.nth Nat.Prime (n-1) by rw [hr,← he]; exact Nat.lt_succ_of_le hqx)
  exact ⟨_,by omega,by omega,hcnt,hr⟩

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1.H1 := reindexD
