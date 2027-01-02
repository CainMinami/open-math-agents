import OMAReductions.R_OeisA237348_conjecture_2_R2
import Mathlib

/-!
The cutoff (k+1) 2^k has at most 6 · 2^k primes by the primorial bound.
This lets us work with ordinary prime pairs at a sparse sequence of
numerical cutoffs, without nested indexing. Only H4 needs a lower bound
on the number of such pairs.
-/

namespace OMA.R_OeisA237348_conjecture_2_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, Nat.primeCounting ((k+1) * 2^k) ≤ 6 * 2^k

def H2 : Prop :=
  ∀ c x n : ℕ, Nat.primeCounting x < n →
    ((Nat.primesLE x).filter (fun p => (p+c).Prime)).card ≤
      ((Ico 1 n).filter (fun i => (Nat.nth Nat.Prime (i-1) + c).Prime)).card

def H3 : Prop :=
  ∀ d : Fin 10, ∃ x : ℕ,
    Nat.primeCounting x ≤ ![2,11,4,15,31,4,2,77,4,7] d ∧
      0 < ((Nat.primesLE x).filter (fun p => (p + 2*(d.val+1)).Prime)).card

def H4 : Prop :=
  ∃ C K : ℕ, ∀ (d : Fin 10) (k : ℕ), K ≤ k →
    2^k ≤ C * (k+1) * ((Nat.primesLE ((k+1)*2^k)).filter
      (fun p => (p + 2*(d.val+1)).Prime)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA237348_conjecture_2_R2.H1 := by
  intro upper transfer seed pairs
  obtain ⟨C, K, supply⟩ := pairs
  refine ⟨2^(K+3) + 16*C, ?_⟩
  intro d n hn
  let c := 2 * (d.val + 1)
  let S := (Ico 1 n).filter fun i => (Nat.nth Nat.Prime (i-1) + c).Prime
  change n ≤ (2^(K+3) + 16*C) * (n.log2 + 1) * S.card
  change ![2,11,4,15,31,4,2,77,4,7] d < n at hn
  by_cases hs : n.log2 < K+3
  · obtain ⟨x, hx, hpos⟩ := seed d
    have hcard : 0 < S.card := hpos.trans_le (transfer c x n (hx.trans_lt hn))
    rw [Nat.log2_eq_log_two] at hs
    have hlt := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hs
    calc
      n ≤ 2^(K+3) + 16*C := by omega
      _ ≤ (2^(K+3) + 16*C) * (n.log2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hcard
  let k := n.log2 - 3
  have he : n.log2 = k + 3 := by dsimp [k]; omega
  have hlo : 8 * 2^k ≤ n := by
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    rw [← Nat.log2_eq_log_two, he, pow_add, mul_comm] at h
    exact h
  have hhi : n < 16 * 2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [← Nat.log2_eq_log_two, he, show (k + 3).succ = k + 4 from rfl, pow_add, mul_comm] at h
    exact h
  have hr : Nat.primeCounting ((k+1) * 2^k) < n := by
    have := upper k
    have hpow : 0 < (2:ℕ)^k := by positivity
    omega
  have hpair := supply d k (by omega)
  have hcount : 2^k ≤ C * (k+1) * S.card :=
    hpair.trans (Nat.mul_le_mul_left _ (transfer c _ n hr))
  calc
    n ≤ 16 * (C * (k+1) * S.card) := hhi.le.trans (Nat.mul_le_mul_left 16 hcount)
    _ = 16*C * (k+1) * S.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_left _ _) (by omega))

end OMA.R_OeisA237348_conjecture_2_R2_H1_R1
