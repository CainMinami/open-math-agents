import OMAReductions.R_oeis_a088502_R2
import Mathlib

/-!
For the first moment in #429335 by @kumagi, the cofactor gap
proved there rules out all composite hits before 2N. Charge
a unit for a prime value, and for later hits use a weight
independent of which prime divides the value. In particular
the second estimate needs only a test for existence of a divisor.

Source: https://oeis.org/A088502 (Pierre Cami).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a088502_R2_H1_R1

open Finset OMA.R_oeis_a088502_R2

private lemma location {N n p : ℕ} (hN : 2 ≤ N) (hn : N ≤ n)
    (hp : p.Prime) (hb : p ∈ Ioc (N^2) (2*N^2)) (hd : p ∣ n^2+n-1) :
    ((n^2+n-1).Prime ∧ n^2+n-1 ∈ Ioc (N^2) (2*N^2)) ∨ 2*N ≤ n := by
  obtain ⟨a,ha⟩ := hd
  rcases factor_gap (hN.trans hn) ha with h|h
  · rw [h,mul_one] at ha
    left
    rw [ha]
    exact ⟨hp,hb⟩
  right
  by_contra! hsmall
  have up : n+1 ≤ 2*N := hsmall
  have bound : n^2+n-1 < 4*N^2 := by
    have z := Nat.mul_self_le_mul_self up
    have hsub : n^2+n-1 ≤ n^2+n := Nat.sub_le _ _
    nlinarith
  have low := Nat.mul_le_mul (mem_Ioc.mp hb).1.le h
  nlinarith

/-- An upper bound for the unweighted count of prime values. -/
def H1 : Prop :=
  let f := fun n : ℕ => n^2+n-1
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    Real.log N * (((Ico N (N^2)).filter fun n =>
      (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)).card : ℝ) ≤ (N:ℝ)/2

/-- A tail estimate with a divisor test and no sum over primes. -/
def H2 : Prop :=
  let f := fun n : ℕ => n^2+n-1
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N → ∃ K : ℕ, N ≤ K ∧ K ≤ N^2 ∧ 8*N*Real.log N ≤ K ∧
    Real.log N * (∑ n ∈ Ico N K with 2*N ≤ n ∧
      ((Ioc (N^2) (2*N^2)).filter fun p => p.Prime ∧ p ∣ f n).Nonempty,
        2*(N:ℝ)^2/f n) ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a088502_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let f := fun n : ℕ => n^2+n-1
  refine ⟨A+B+2,?_⟩
  intro N h
  have hN : 2 ≤ N := by omega
  obtain ⟨K,lo,hi,hk,tail⟩ := hB N (by omega)
  refine ⟨K,lo,hi,hk,?_⟩
  let P := fun n => (Ioc (N^2) (2*N^2)).filter fun p => p.Prime ∧ p ∣ f n
  let w := fun n => ∑ p ∈ P n, (p:ℝ)/f n
  let hit := fun n => (f n).Prime ∧ f n ∈ Ioc (N^2) (2*N^2)
  let late := fun n => 2*N ≤ n ∧ (P n).Nonempty
  have sub : Ico N K ⊆ Ico N (N^2) := by
    intro n hn
    obtain ⟨a,b⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr ⟨a,b.trans_le hi⟩
  have swap : (∑ p ∈ Ioc (N^2) (2*N^2) with p.Prime,
      ∑ n ∈ Ico N K with p ∣ f n, (p:ℝ)/f n) = ∑ n ∈ Ico N K, w n := by
    simp_rw [sum_filter (fun n => _ ∣ f n)]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_filter, filter_filter]
  have bound : (∑ n ∈ Ico N K, w n) ≤
      (∑ n ∈ Ico N K with hit n, (1:ℝ)) +
        ∑ n ∈ Ico N K with late n, 2*(N:ℝ)^2/f n := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hw := root_weight hN (sub hn) (show f n = n^2+n-1 from rfl)
    by_cases good : hit n
    · have eq : (if hit n then w n = 1 else 5*w n ≤ 1) := hw.2.2
      rw [if_pos good] at eq ⊢
      rw [eq]
      exact le_add_of_nonneg_right (by split <;> positivity)
    rw [if_neg good, zero_add]
    by_cases he : (P n).Nonempty
    · obtain ⟨p,hp⟩ := he
      obtain ⟨hb,pr,dv⟩ := mem_filter.mp hp
      have hl := (location hN (mem_Ico.mp hn).1 pr hb dv).resolve_left good
      have le : late n := ⟨hl,p,hp⟩
      rw [if_pos le]
      exact hw.2.1
    · have hz : w n = 0 := by
        dsimp only [w]
        rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
      rw [hz]
      split <;> positivity
  have hc : ((Ico N K).filter hit).card ≤ ((Ico N (N^2)).filter hit).card :=
    card_le_card (filter_subset_filter _ sub)
  have he : (∑ n ∈ Ico N K with hit n, (1:ℝ)) ≤
      (((Ico N (N^2)).filter hit).card : ℝ) := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  rw [swap]
  refine (mul_le_mul_of_nonneg_left (bound.trans (add_le_add he le_rfl)) hl).trans ?_
  rw [mul_add]
  refine (add_le_add (hA N (by omega)) tail).trans ?_
  linarith

end OMA.R_oeis_a088502_R2_H1_R1
