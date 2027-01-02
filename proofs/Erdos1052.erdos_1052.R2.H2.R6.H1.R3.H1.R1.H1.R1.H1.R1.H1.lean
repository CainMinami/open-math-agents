import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
`Erdos1052.erdos_1052.R2.H2.R6.H1.R3.H1.R1.H1.R1.H1.R1.H1`: for odd powerful `c ≤ 150` the
hypotheses `3 ∣ ∏_{p ∣ c} (1 + p ^ v_p(c))` and `1/100 < Σ_{d ∣ c, 1 < d} 1/d` force `c = 125`:
the odd powerful numbers up to `150` are `1, 9, 25, 27, 49, 81, 121, 125`, and only at
`c = 125` does `3` divide the product (`1 + 5 ^ 3 = 126`).
At `c = 125` the balance equation cannot hold: its 3-adic valuation is `≥ 2` on the left (the
factor `126` already contributes `v_3 = 2`) and at most `1` on the right (the right side is
`2 ^ (a+1) * 125 * ∏ S` and among the primes of `S` only `3` contributes a factor `3`).
So the hypotheses are inconsistent and `K = 0` works.
-/

namespace Aux

open Finset

private lemma cls (c : ℕ) (hc : c ≤ 150) (hodd : Odd c)
    (hpow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (h3 : 3 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
    (hsum : (1 / 100 : ℚ) < ∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) :
    c = 125 := by
  interval_cases c <;> first
    | rfl
    | (exfalso; revert hodd hpow h3 hsum; decide +kernel)

private lemma prod125 : (∏ q ∈ (125 : ℕ).primeFactors, (1 + q ^ (125 : ℕ).factorization q)) = 126 := by
  have hf : (125 : ℕ).primeFactors = {5} := by decide +kernel
  have he : (125 : ℕ).factorization 5 = 3 := by
    have h : (125 : ℕ) = 5 ^ 3 := by norm_num
    rw [h, Nat.factorization_pow_self (by norm_num : Nat.Prime 5)]
  rw [hf, Finset.prod_singleton, he]
  norm_num

private lemma fact3 {n : ℕ} (hn : n ≠ 0) : n.factorization 3 = 0 ↔ ¬ 3 ∣ n := by
  constructor
  · intro h hd
    have hpos : 0 < n.factorization 3 :=
      (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hn hd
    omega
  · intro hd
    exact Nat.factorization_eq_zero_of_not_dvd hd

end Aux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hc150 hodd hpow h3 hsum
  have hc : c = 125 := Aux.cls c hc150 hodd hpow h3 hsum
  subst hc
  refine ⟨0, ?_⟩
  intro a S ha hS4 hS heq
  rw [Aux.prod125] at heq
  -- `heq : ((2 ^ a + 1) * 126) * ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * 125) * ∏ p ∈ S, p`
  -- left 3-adic valuation
  have hne1 : (2 ^ a + 1) ≠ 0 := by positivity
  have hne126 : (126 : ℕ) ≠ 0 := by norm_num
  have hne2 : (2 : ℕ) ≠ 0 := by norm_num
  have hne63 : (2 ^ a * 125) ≠ 0 := by positivity
  have hneP1 : (∏ p ∈ S, (1 + p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have := (hS p hp).1
    have := this.two_le
    omega
  have hneP2 : (∏ p ∈ S, p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hS p hp).1.ne_zero
  -- the valuation of the left side
  have hL1 : (((2 ^ a + 1) * 126) * ∏ p ∈ S, (1 + p)).factorization 3 =
      (2 ^ a + 1).factorization 3 + (126 : ℕ).factorization 3 +
        (∏ p ∈ S, (1 + p)).factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hne1 hne126) hneP1, Nat.factorization_mul hne1 hne126]
    simp [Finsupp.add_apply, add_assoc]
  have h126 : (126 : ℕ).factorization 3 = 2 := by decide +kernel
  -- the valuation of the right side
  have hR1 : (2 * (2 ^ a * 125) * ∏ p ∈ S, p).factorization 3 =
      (∏ p ∈ S, p).factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hne2 hne63) hneP2, Nat.factorization_mul hne2 hne63]
    have h2 : (2 : ℕ).factorization 3 = 0 := (Aux.fact3 (by norm_num : (2:ℕ) ≠ 0)).mpr (by norm_num)
    have h2a : (2 ^ a).factorization 3 = 0 := by
      rw [Aux.fact3 (by positivity : (2 ^ a : ℕ) ≠ 0)]
      intro hd
      have h32 : (3 : ℕ) ∣ 2 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow hd
      norm_num at h32
    have h125 : (125 : ℕ).factorization 3 = 0 := (Aux.fact3 (by norm_num : (125:ℕ) ≠ 0)).mpr (by norm_num)
    simp [Finsupp.add_apply, h2, h2a, h125]
  -- the product valuation: at most 1
  have hP : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).1.ne_zero)]
    have hterm : ∀ p ∈ S, p.factorization 3 = if p = 3 then 1 else 0 := by
      intro p hp
      rcases eq_or_ne p 3 with rfl | hne
      · simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 3)]
      · have h0 : p.factorization 3 = 0 := (Aux.fact3 (hS p hp).1.ne_zero).mpr (fun hd =>
          (Ne.symm hne) ((Nat.dvd_prime (hS p hp).1).mp hd |>.resolve_left (by decide)))
        rw [h0]
        simp [hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
    have hsub : S.filter (fun p => p = 3) ⊆ {3} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_singleton] at hx ⊢
      exact hx.2
    exact (Finset.card_le_card hsub).trans (by simp)
  -- compare
  have hval := congrArg (fun n => n.factorization 3) heq
  rw [hL1, hR1] at hval
  omega
