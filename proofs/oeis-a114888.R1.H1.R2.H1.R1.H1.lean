import OMAReductions.R_oeis_a114888_R1_H1_R2_H1_R1
import Mathlib

open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

private theorem localOddD (p e : ℕ) (hp : p.Prime) (ho : Odd p) (he : Odd e) :
    2 ∣ σ 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,sum_range_succ,pow_one]
    exact even_iff_two_dvd.mp (Odd.add_odd (by decide : Odd (1:ℕ)) ho)
  | succ k ih =>
    rw [show 2*(k+1)+1+1 = 2*k+1+1+1+1 by omega,sum_range_succ,sum_range_succ,add_assoc]
    exact dvd_add ih (even_iff_two_dvd.mp (ho.pow.add_odd ho.pow))

private theorem parityD (n k : ℕ) (ho : Odd n) (hb : Odd (sopfr n))
    (hk : σ 1 n = k*n) :
    Odd (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ∧
    2^(n.primeFactors.filter (fun p => Odd (n.factorization p))).card ∣ k := by
  have hn : n ≠ 0 := by obtain ⟨a,ha⟩ := ho; omega
  have hs : ∀ p ∈ n.primeFactors, Odd p :=
    fun _ h => ho.of_dvd_nat (Nat.mem_primeFactors.mp h).2.1
  constructor
  · rw [← odd_sum_iff_odd_card_odd (fun p => n.factorization p)]
    have hcount : ∑ p ∈ n.primeFactors, n.factorization p = n.primeFactorsList.length := by
      have h := Multiset.toFinset_sum_count_eq (n.primeFactorsList : Multiset ℕ)
      simp only [Multiset.coe_count, Multiset.coe_card,
        Nat.primeFactorsList_count_eq] at h
      exact h
    rw [hcount]
    have eqm : ∀ l : List ℕ, (∀ p ∈ l, Odd p) → l.sum%2 = l.length%2 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha := Nat.odd_iff.mp (hl a (by simp))
        have ht := ih (fun p hp => hl p (by simp [hp]))
        rw [List.sum_cons,List.length_cons]
        omega
    rw [Nat.odd_iff,← eqm _ (fun p h => hs p (List.mem_toFinset.mpr h))]
    exact Nat.odd_iff.mp hb
  · apply ((Nat.coprime_two_left.mpr ho).pow_left _).dvd_of_dvd_mul_right
    rw [← hk,isMultiplicative_sigma.multiplicative_factorization _ hn]
    let s := n.primeFactors.filter (fun p => Odd (n.factorization p))
    have hd : (∏ _p ∈ s, 2) ∣ ∏ p ∈ s, σ 1 (p^n.factorization p) := by
      apply prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      exact localOddD p _ (Nat.mem_primeFactors.mp hm).1 (hs p hm) he
    rw [prod_const] at hd
    exact hd.trans (prod_dvd_prod_of_subset s n.primeFactors (fun p => σ 1 (p^n.factorization p))
      (filter_subset _ _))

theorem OMA.solution : OMA.R_oeis_a114888_R1_H1_R2_H1_R1.H1 := parityD
