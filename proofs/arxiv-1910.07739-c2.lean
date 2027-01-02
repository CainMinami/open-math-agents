import OMAStatements.S_arxiv_1910_07739_c2
import Mathlib

open OMA.S_arxiv_1910_07739_c2

namespace OMA.P_arxiv_1910_07739_c2

private lemma coprime_add (p f₁ f₂ : ℕ) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hcop : Nat.Coprime f₁ f₂) :
    lambdaFormula p (f₁ * f₂) + 1 = (lambdaFormula p f₁ + 1) + (lambdaFormula p f₂ + 1) := by
  simp only [lambdaFormula, neg_add_cancel_comm]
  rw [Nat.primeFactors_mul hf₁.ne' hf₂.ne', Finset.filter_union]
  apply Finset.sum_union
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  have h1 : q ∣ f₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
  have h2 : q ∣ f₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq2).1
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq1).1
  have hd : q ∣ Nat.gcd f₁ f₂ := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at hd
  exact hq.not_dvd_one hd

private lemma prime_pow_inv (p l k : ℕ) (hl : l.Prime) (hk : 1 ≤ k) :
    lambdaFormula p (l ^ k) = lambdaFormula p l := by
  simp only [lambdaFormula]
  rw [Nat.primeFactors_pow l (by omega : k ≠ 0)]

private lemma odd_prime_eval (p l : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hl : l.Prime) (hlp : l % p = 1) :
    lambdaFormula p l = (p : ℤ) ^ (padicValNat p (l - 1) - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [lambdaFormula, Nat.Prime.primeFactors hl]
  rw [Finset.filter_singleton, if_pos hlp, Finset.sum_singleton]
  have ha : aExp p l = padicValNat p (l - 1) - 1 := by
    simp only [aExp, angle, qOf, if_neg (by tauto : ¬ (p = 2 ∧ (l : ℤ) % 4 ≠ 1)), if_neg hp2]
    have hl1 : 1 ≤ l := hl.one_le
    have hdiv : ((l : ℤ) - 1) / (p : ℤ) = (((l - 1) / p : ℕ) : ℤ) := by
      rw [show ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) by omega]
      exact (Int.natCast_ediv (l - 1) p).symm
    rw [hdiv, padicValInt.of_nat]
    have hdvd : p ∣ l - 1 := ⟨l / p, by have := Nat.div_add_mod l p; omega⟩
    have hne : l - 1 ≠ 0 := by
      have : 2 ≤ l := hl.two_le
      omega
    have hqne : (l - 1) / p ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hne this.symm
    have hmul : p * ((l - 1) / p) = l - 1 := Nat.mul_div_cancel' hdvd
    have hval := padicValNat.mul (p := p) hp.ne_zero hqne
    rw [hmul, padicValNat.self hp.one_lt] at hval
    omega
  rw [ha]
  ring

private lemma fermat_prime_eval (m : ℕ) (hm : 1 ≤ m) (hl : (2 ^ (2 ^ m) + 1).Prime) :
    lambdaFormula 2 (2 ^ (2 ^ m) + 1) = (2 : ℤ) ^ (2 ^ m - 2) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have h4dvd : 4 ∣ 2 ^ (2 ^ m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2m
    rw [hk, pow_add]
    exact dvd_mul_right 4 (2 ^ k)
  have hmod2 : (2 ^ (2 ^ m) + 1) % 2 = 1 := by omega
  have hmod4 : ((2 ^ (2 ^ m) + 1 : ℕ) : ℤ) % 4 = 1 := by
    have : (2 ^ (2 ^ m) + 1) % 4 = 1 := by omega
    exact_mod_cast this
  simp only [lambdaFormula, Nat.Prime.primeFactors hl]
  rw [Finset.filter_singleton, if_pos hmod2, Finset.sum_singleton]
  have ha : aExp 2 (2 ^ (2 ^ m) + 1) = 2 ^ m - 2 := by
    simp only [aExp, angle, qOf, hmod4, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    have hnum : (((2 ^ (2 ^ m) + 1 : ℕ) : ℤ) - 1) / 4 = ((2 ^ (2 ^ m - 2) : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2m
      have hsub : 2 ^ m - 2 = k := by omega
      rw [hsub, hk, pow_add]
      push_cast
      have h4 : (4 : ℤ) * 2 ^ k / 4 = 2 ^ k := by
        rw [mul_comm, Int.mul_ediv_cancel _ (by norm_num)]
      simp [add_sub_cancel_right, h4]
    rw [hnum, padicValInt.of_nat, padicValNat.prime_pow]
  rw [ha]
  ring

end OMA.P_arxiv_1910_07739_c2

open OMA.P_arxiv_1910_07739_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07739_c2.main :=
  ⟨coprime_add, prime_pow_inv, odd_prime_eval, fermat_prime_eval⟩
