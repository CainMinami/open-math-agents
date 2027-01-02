import OMAStatements.S_mo_293764_c2
import Mathlib

namespace OMA.P293764

open OMA.S_mo_293764_c2 Polynomial

/-- The first 25 primes. -/
def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

/-- The `i`-th prime of the list. -/
def pt (i : ℕ) : ℕ := ps.getD i 0

/-- Product of the differences of the `i`-th point with the other first `N` points. -/
def den (N i : ℕ) : ℤ := ∏ j ∈ (Finset.range N).erase i, ((pt i : ℤ) - pt j)

/-- Integer divided-difference weights for the first `N` points. -/
def wt (N i : ℕ) : ℤ := (∏ a ∈ Finset.range N, den N a) / den N i

theorem pt_prime : ∀ i < 25, (pt i).Prime := by decide +kernel

theorem moments : ∀ N ≤ 25, ∀ e < N - 1,
    ∑ i ∈ Finset.range N, wt N i * (pt i : ℤ) ^ e = 0 := by decide +kernel

theorem certs : ∀ k ≤ 10, ∀ l ≤ 10, (¬ (Odd k ∧ Odd l) ∨ k + l ∉ ({2, 4, 6, 8, 12} : Finset ℕ)) →
    ∑ i ∈ Finset.range (k + l + 5), wt (k + l + 5) i * (conv k l (pt i) : ℤ) ≠ 0 := by
  decide +kernel


theorem sigma_le (k m : ℕ) : ArithmeticFunction.sigma k m ≤ m ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_apply]
  calc ∑ d ∈ m.divisors, d ^ k ≤ ∑ _d ∈ m.divisors, m ^ k :=
        Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k
    _ = m.divisors.card * m ^ k := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)
    _ = m ^ (k + 1) := by ring

theorem conv_le (k l n : ℕ) : conv k l n ≤ n ^ (k + l + 3) := by
  unfold conv
  calc ∑ m ∈ Finset.Ico 1 n, ArithmeticFunction.sigma k m * ArithmeticFunction.sigma l (n - m)
      ≤ ∑ _m ∈ Finset.Ico 1 n, n ^ (k + 1) * n ^ (l + 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m ≤ n := (Finset.mem_Ico.mp hm).2.le
        exact Nat.mul_le_mul ((sigma_le k m).trans (Nat.pow_le_pow_left hm' _))
          ((sigma_le l (n - m)).trans (Nat.pow_le_pow_left (Nat.sub_le n m) _))
    _ = (n - 1) * (n ^ (k + 1) * n ^ (l + 1)) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ n * (n ^ (k + 1) * n ^ (l + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    _ = n ^ (k + l + 3) := by ring

theorem natDegree_le_of_bound (Q : ℝ[X]) (E : ℕ)
    (h : ∀ p : ℕ, p.Prime → |Q.eval (p : ℝ)| ≤ (p : ℝ) ^ E) : Q.natDegree ≤ E := by
  by_contra hlt
  push Not at hlt
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hlt
  have hdeg : (X ^ E : ℝ[X]).degree < Q.degree := by
    exact degree_lt_degree (by rwa [natDegree_X_pow])
  have ht := Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt Q (X ^ E) hdeg
    (pow_ne_zero _ X_ne_zero)
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht 2
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (⌈N⌉₊ + 1)
  have hNp : N ≤ (p : ℝ) := by
    have h1 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    have h2 : (⌈N⌉₊ : ℝ) ≤ p := by exact_mod_cast (Nat.le_succ _).trans hpN
    linarith
  have h2 := hN p hNp
  have hpos : (0 : ℝ) < (p : ℝ) ^ E := pow_pos (by exact_mod_cast hp.pos) E
  simp only [eval_pow, eval_X] at h2
  rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at h2
  have := h p hp
  linarith

/-- The substitution used at primes: variable `0` goes to `X`, variable `i + 1` to `1 + X ^ i`. -/
noncomputable def subst (j : ℕ) : ℝ[X] := if j = 0 then X else 1 + X ^ (j - 1)

theorem vals_prime {p : ℕ} (hp : p.Prime) (j : ℕ) : (subst j).eval (p : ℝ) = vals p j := by
  unfold subst vals
  split_ifs with hj
  · simp
  · have := ArithmeticFunction.sigma_apply_prime_pow (k := j - 1) (i := 1) hp
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]

theorem eval_subst (F : MvPolynomial ℕ ℝ) {p : ℕ} (hp : p.Prime) :
    (MvPolynomial.aeval subst F).eval (p : ℝ) = MvPolynomial.eval (vals p) F := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply,
    ← MvPolynomial.aeval_eq_eval]
  have hf : (fun j => Polynomial.aeval (p : ℝ) (subst j)) = vals p :=
    funext fun j => by rw [Polynomial.coe_aeval_eq_eval, vals_prime hp]
  rw [hf]

theorem eval_aeval_X0 (v : ℕ → ℝ) (P : ℝ[X]) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X 0) P) = P.eval (v 0) := by
  rw [← MvPolynomial.aeval_eq_eval,
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval v) (MvPolynomial.X 0) P,
    MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]

theorem lin_to_poly {k l : ℕ} (h : HasLinearClosedForm k l) : HasPolynomialClosedForm k l := by
  obtain ⟨r, P, hP⟩ := h
  refine ⟨∑ i ∈ Finset.range (r + 1),
    Polynomial.aeval (MvPolynomial.X 0) (P i) * MvPolynomial.X (i + 1), fun n hn => ?_⟩
  rw [hP n hn, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_X, eval_aeval_X0]
  simp [vals]

theorem moment_poly (Q : ℝ[X]) (N : ℕ) (hN : N ≤ 25) (hQ : Q.natDegree < N - 1) :
    ∑ i ∈ Finset.range N, (wt N i : ℝ) * Q.eval (pt i : ℝ) = 0 := by
  simp_rw [eval_eq_sum_range' hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  have h := moments N hN e (Finset.mem_range.mp he)
  have h' : ∑ i ∈ Finset.range N, (wt N i : ℝ) * (pt i : ℝ) ^ e = 0 := by exact_mod_cast h
  calc ∑ i ∈ Finset.range N, (wt N i : ℝ) * (Q.coeff e * (pt i : ℝ) ^ e)
      = Q.coeff e * ∑ i ∈ Finset.range N, (wt N i : ℝ) * (pt i : ℝ) ^ e := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h', mul_zero]

theorem no_poly (k l : ℕ) (hkl : k + l ≤ 20)
    (hc : ∑ i ∈ Finset.range (k + l + 5), wt (k + l + 5) i * (conv k l (pt i) : ℤ) ≠ 0) :
    ¬ HasPolynomialClosedForm k l := by
  rintro ⟨F, hF⟩
  have hQp : ∀ p : ℕ, p.Prime → (MvPolynomial.aeval subst F).eval (p : ℝ) = conv k l p :=
    fun p hp => by rw [eval_subst F hp, hF p hp.one_lt.le]
  have hdeg : (MvPolynomial.aeval subst F).natDegree ≤ k + l + 3 :=
    natDegree_le_of_bound _ _ fun p hp => by
      rw [hQp p hp, abs_of_nonneg (by positivity)]
      exact_mod_cast conv_le k l p
  have hm := moment_poly (MvPolynomial.aeval subst F) (k + l + 5) (by omega) (by omega)
  apply hc
  have h : ∑ i ∈ Finset.range (k + l + 5), (wt (k + l + 5) i : ℝ) * (conv k l (pt i) : ℝ) = 0 := by
    rw [← hm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hQp _ (pt_prime i (by simp at hi; omega))]
  exact_mod_cast h

end OMA.P293764

theorem OMA.solution : type_of% @OMA.S_mo_293764_c2.main := by
  have H : ∀ k ≤ 10, ∀ l ≤ 10,
      (¬ (Odd k ∧ Odd l) ∨ k + l ∉ ({2, 4, 6, 8, 12} : Finset ℕ)) →
      ¬ OMA.S_mo_293764_c2.HasLinearClosedForm k l ∧
        ¬ OMA.S_mo_293764_c2.HasPolynomialClosedForm k l := fun k hk l hl h =>
    have hp := OMA.P293764.no_poly k l (by omega) (OMA.P293764.certs k hk l hl h)
    ⟨fun h' => hp (OMA.P293764.lin_to_poly h'), hp⟩
  exact ⟨fun k l hk hl h => H k hk l hl (Or.inl h), fun k l hk hl h => H k hk l hl (Or.inr h)⟩
