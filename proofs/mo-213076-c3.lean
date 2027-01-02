import OMAStatements.S_mo_213076_c3
import Mathlib

/-!
Proof of OMA.S_mo_213076_c3.main (MathOverflow 213076).

1. Expanding the generating function gives the alternating even Vandermonde sum.
2. Evaluating at `(3, 2, 2)` yields `-1`, ruling out bare natural binomials.
3. Evaluating at `k = l = 3` gives the cubic `(n^3 - 12 n^2 + 29 n - 6) / 6`,
   whose middle-root check at `n = 4` rules out any scaled generalized binomial
   coefficient in `n` over `ℂ`.
4. Along the diagonal `(2k, k, k)`, writing `zeta = (1 + I) / sqrt 2` expresses
   `altEvenCoeff (2k) k k = ((zeta^k + zetaBar^k) / 2) * T k`, where
   `T k = [X^k] (1 + sqrt 2 * X + X^2)^k > 0`.
   Differentiating `(X^2 - 1) * (1 + sqrt 2 * X + X^2)^(m + 1)` yields the exact
   recurrence `(m + 2) * T (m + 2) = sqrt 2 * (2m + 3) * T (m + 1) + 2(m + 1) * T m`,
   from which a contraction bound gives `T (k + 1) / T k -> 2 + sqrt 2`.
   Any hypergeometric recurrence over `ℂ` for an integer sequence descends via a
   `ℚ`-linear functional to `ℚ[X]`. On every nonvanishing progression `d * m + r`,
   either zeros force `P = Q = 0` or the ratio along steps divisible by `4` tends
   to the irrational limit `(-1)^s * (2 + sqrt 2)^(4s)`, contradicting convergence
   of a rational function over `ℚ`.
-/

namespace OMA.P_mo_213076_c3

open Polynomial Complex Filter
open scoped Topology
open OMA.S_mo_213076_c3

/-! Part 1: Generating function equals the alternating even sum -/

lemma even_sum {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), (if Even j then g j else 0) =
      ∑ i ∈ Finset.range N, g (2 * i) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : Even (2 * N) := even_two_mul N
    have h2 : ¬ Even (2 * N + 1) := by
      rw [Nat.not_even_iff_odd]
      exact odd_two_mul_add_one N
    rw [if_pos h1, if_neg h2, add_zero]

lemma even_part_poly (k : ℕ) :
    C (1 / 2 : ℂ) * ((1 + C I * X) ^ k + (1 - C I * X) ^ k) =
      ∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) := by
  have h1 : (1 + C I * X : ℂ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1), (C I * X) ^ j * (k.choose j : ℂ[X]) := by
    rw [add_comm, add_pow]
    simp
  have h2 : (1 - C I * X : ℂ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1), (-(C I * X)) ^ j * (k.choose j : ℂ[X]) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp
  have h3 : (1 + C I * X : ℂ[X]) ^ k + (1 - C I * X) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (if Even j then 2 * ((C I * X) ^ j * (k.choose j : ℂ[X])) else 0) := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Even j
    · rw [if_pos hj, hj.neg_pow]
      ring
    · rw [if_neg hj, (Nat.not_even_iff_odd.mp hj).neg_pow]
      ring
  have h4 : ∑ j ∈ Finset.range (k + 1),
        (if Even j then 2 * ((C I * X) ^ j * (k.choose j : ℂ[X])) else 0) =
      ∑ j ∈ Finset.range (2 * (k + 1)),
        (if Even j then 2 * ((C I * X) ^ j * (k.choose j : ℂ[X])) else 0) := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      have hc : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc]
  rw [h3, h4, even_sum (fun j => 2 * ((C I * X : ℂ[X]) ^ j * (k.choose j : ℂ[X]))) (k + 1),
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hI : (I : ℂ) ^ (2 * i) = (-1 : ℂ) ^ i := by
    rw [pow_mul, Complex.I_sq]
  have hw : (C I * X : ℂ[X]) ^ (2 * i) = C ((-1 : ℂ) ^ i) * X ^ (2 * i) := by
    rw [mul_pow, ← C_pow, hI]
  have h12 : C (1 / 2 : ℂ) * (2 : ℂ[X]) = 1 := by
    have h2' : (2 : ℂ[X]) = C (2 : ℂ) := (map_ofNat C 2).symm
    rw [h2', ← C_mul]
    norm_num
  have hc : C ((k.choose (2 * i) : ℕ) : ℂ) = ((k.choose (2 * i) : ℕ) : ℂ[X]) := by simp
  rw [hw, C_mul, hc]
  calc C (1 / 2 : ℂ) * (2 * (C ((-1 : ℂ) ^ i) * X ^ (2 * i) * (k.choose (2 * i) : ℂ[X])))
      = (C (1 / 2 : ℂ) * 2) * (C ((-1 : ℂ) ^ i) * X ^ (2 * i) * (k.choose (2 * i) : ℂ[X])) := by
        ring
    _ = C ((-1 : ℂ) ^ i) * (k.choose (2 * i) : ℂ[X]) * X ^ (2 * i) := by
        rw [h12]
        ring

lemma coeff_even_part (k m : ℕ) :
    (C (1 / 2 : ℂ) * ((1 + C I * X) ^ k + (1 - C I * X) ^ k)).coeff m =
      if Even m then (-1 : ℂ) ^ (m / 2) * (k.choose m : ℂ) else 0 := by
  rw [even_part_poly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hm : Even m
  · rw [if_pos hm]
    rcases hm with ⟨t, ht⟩
    have ht2 : m = 2 * t := by omega
    have hdiv : m / 2 = t := by omega
    rw [hdiv]
    by_cases htk : t < k + 1
    · rw [Finset.sum_eq_single t]
      · simp [ht2]
      · intro i _ hit
        rw [if_neg (by omega)]
      · intro htmem
        exact False.elim (htmem (Finset.mem_range.mpr htk))
    · have hcz : k.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have hne : m ≠ 2 * i := by
      intro heq
      exact hm ⟨i, by omega⟩
    rw [if_neg hne]

lemma coeff_one_add_X_pow (m r : ℕ) :
    (((1 : ℂ[X]) + X) ^ m).coeff r = (m.choose r : ℂ) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (X ^ i * (1 : ℂ[X]) ^ (m - i) * (m.choose i : ℂ[X])).coeff r =
        if r = i then (m.choose i : ℂ) else 0 := by
    intro i _
    rw [one_pow, mul_one, mul_comm]
    have hc : (m.choose i : ℂ[X]) = C ((m.choose i : ℕ) : ℂ) := by simp
    rw [hc, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hrm : r < m + 1
  · rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      rw [if_neg (Ne.symm hir)]
    · intro hr
      exact False.elim (hr (Finset.mem_range.mpr hrm))
  · have hcz : m.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hcz, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

lemma altEvenCoeff_eq_altEvenSum (n k l : ℕ) :
    altEvenCoeff n k l = (altEvenSum n k l : ℂ) := by
  unfold altEvenCoeff altEvenSum
  rw [Polynomial.coeff_mul]
  let g1 : ℕ → ℂ := fun a => (C (1 / 2 : ℂ) * ((1 + C I * X) ^ k + (1 - C I * X) ^ k)).coeff a
  let g2 : ℕ → ℂ := fun b => ((1 + X : ℂ[X]) ^ (n - k)).coeff b
  change ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l, g1 x.1 * g2 x.2 = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g1 a * g2 b) l]
  dsimp only [g1, g2]
  simp_rw [coeff_even_part, coeff_one_add_X_pow]
  have hif : ∀ j : ℕ,
      (if Even j then (-1 : ℂ) ^ (j / 2) * (k.choose j : ℂ) else 0) * ((n - k).choose (l - j) : ℂ) =
      if Even j then (-1 : ℂ) ^ (j / 2) * (k.choose j : ℂ) * ((n - k).choose (l - j) : ℂ) else 0 := by
    intro j
    by_cases hj : Even j <;> simp [hj]
  simp_rw [hif]
  have hsub : ∑ j ∈ Finset.range (l + 1),
        (if Even j then (-1 : ℂ) ^ (j / 2) * (k.choose j : ℂ) * ((n - k).choose (l - j) : ℂ) else 0) =
      ∑ j ∈ Finset.range (2 * (l / 2 + 1)),
        (if Even j then (-1 : ℂ) ^ (j / 2) * (k.choose j : ℂ) * ((n - k).choose (l - j) : ℂ) else 0) := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      have hodd : ¬ Even j := by
        rw [Nat.not_even_iff_odd]
        refine ⟨l / 2, ?_⟩
        omega
      rw [if_neg hodd]
  rw [hsub, even_sum (fun j => (-1 : ℂ) ^ (j / 2) * (k.choose j : ℂ) * ((n - k).choose (l - j) : ℂ))]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  have hdiv : 2 * i / 2 = i := by omega
  rw [hdiv]

/-! Part 2: Polynomial zero criterion and non-existence of bare or generalized binomial forms -/

lemma poly_eq_zero_of_infinite_nat_roots {K : Type*} [Field K] [CharZero K]
    (p : K[X]) (h : ∀ N : ℕ, ∃ m ≥ N, p.eval (m : K) = 0) : p = 0 := by
  classical
  by_contra hp
  have hinf : Set.Infinite {m : ℕ | p.eval (m : K) = 0} := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    rcases h (N + 1) with ⟨m, hm, hpm⟩
    exact ⟨m, hpm, by omega⟩
  have himg : Set.Infinite ((fun m : ℕ => (m : K)) '' {m : ℕ | p.eval (m : K) = 0}) :=
    hinf.image (Nat.cast_injective.injOn)
  have hsub : ((fun m : ℕ => (m : K)) '' {m : ℕ | p.eval (m : K) = 0}) ⊆ (p.roots.toFinset : Set K) := by
    rintro x ⟨m, hm, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hm
  exact himg (p.roots.toFinset.finite_toSet.subset hsub)

lemma no_bare_choose :
    ¬ ∃ a b : ℕ → ℕ → ℕ → ℕ,
      ∀ n k l : ℕ, k ≤ n → l ≤ k →
        altEvenCoeff n k l = (((a n k l).choose (b n k l) : ℕ) : ℂ) := by
  rintro ⟨a, b, hab⟩
  have h := hab 3 2 2 (by omega) (by omega)
  rw [altEvenCoeff_eq_altEvenSum] at h
  have hval : altEvenSum 3 2 2 = -1 := by decide
  rw [hval] at h
  have hre := congrArg Complex.re h
  simp only [Int.cast_neg, Int.cast_one, neg_re, one_re, natCast_re] at hre
  have hnn : (0 : ℝ) ≤ ((a 3 2 2).choose (b 3 2 2) : ℝ) := Nat.cast_nonneg _
  linarith

lemma choose_two_cast (m : ℕ) :
    (m.choose 2 : ℂ) = (m : ℂ) * ((m : ℂ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

lemma choose_three_cast (m : ℕ) :
    (m.choose 3 : ℂ) = (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, choose_two_cast]
    push_cast
    ring

lemma altEvenSum_three_three (n : ℕ) (hn : 3 ≤ n) :
    (altEvenSum n 3 3 : ℂ) =
      (1 / 6 : ℂ) * ((n : ℂ) ^ 3 - 12 * (n : ℂ) ^ 2 + 29 * (n : ℂ) - 6) := by
  have hsum : altEvenSum n 3 3 =
      ((n - 3).choose 3 : ℤ) - 3 * ((n - 3).choose 1 : ℤ) := by
    unfold altEvenSum
    have hrange : (3 / 2 + 1 : ℕ) = 2 := by omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, pow_zero, mul_zero, Nat.choose_zero_right, Nat.sub_zero, one_mul,
      pow_one, mul_one, neg_mul]
    have hc32 : Nat.choose 3 2 = 3 := by decide
    have hs32 : (3 - 2 : ℕ) = 1 := by omega
    rw [hc32, hs32]
    ring
  rw [hsum]
  push_cast
  rw [choose_three_cast, Nat.choose_one_right]
  have hcast : ((n - 3 : ℕ) : ℂ) = (n : ℂ) - 3 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hcast]
  ring

lemma no_gen_choose :
    ¬ ∃ (c a b : ℕ → ℕ → ℂ) (d : ℕ → ℕ → ℕ),
      ∀ n k l : ℕ, k ≤ n → l ≤ k →
        altEvenCoeff n k l =
          c k l * (∏ j ∈ Finset.range (d k l), (a k l * (n : ℂ) + b k l - (j : ℂ))) /
            ((d k l).factorial : ℂ) := by
  rintro ⟨c, a, b, d, h⟩
  set c0 : ℂ := c 3 3
  set a0 : ℂ := a 3 3
  set b0 : ℂ := b 3 3
  set d0 : ℕ := d 3 3
  let P : ℂ[X] := C (1 / 6 : ℂ) * (X ^ 3 - C 12 * X ^ 2 + C 29 * X - C 6)
  let Q : ℂ[X] :=
    C (c0 / (d0.factorial : ℂ)) * ∏ j ∈ Finset.range d0, (C a0 * X + C (b0 - (j : ℂ)))
  have hPQ_eval : ∀ n : ℕ, 3 ≤ n → P.eval (n : ℂ) = Q.eval (n : ℂ) := by
    intro n hn
    have h1 := h n 3 3 hn (le_refl 3)
    rw [altEvenCoeff_eq_altEvenSum, altEvenSum_three_three n hn] at h1
    have hP : P.eval (n : ℂ) =
        (1 / 6 : ℂ) * ((n : ℂ) ^ 3 - 12 * (n : ℂ) ^ 2 + 29 * (n : ℂ) - 6) := by
      simp [P]
    have hQ : Q.eval (n : ℂ) =
        c0 * (∏ j ∈ Finset.range d0, (a0 * (n : ℂ) + b0 - (j : ℂ))) / (d0.factorial : ℂ) := by
      simp only [Q, eval_mul, eval_C, eval_prod, eval_add, eval_X]
      have hprod : ∏ x ∈ Finset.range d0, (a0 * (n : ℂ) + (b0 - (x : ℂ))) =
          ∏ j ∈ Finset.range d0, (a0 * (n : ℂ) + b0 - (j : ℂ)) := by
        apply Finset.prod_congr rfl
        intro j _
        ring
      rw [hprod]
      ring
    rw [hP, hQ]
    exact h1
  have hPQ : P = Q := by
    have hsub : P - Q = 0 := by
      apply poly_eq_zero_of_infinite_nat_roots (P - Q)
      intro N
      refine ⟨max N 3, le_max_left N 3, ?_⟩
      rw [eval_sub, hPQ_eval (max N 3) (le_max_right N 3), sub_self]
    exact sub_eq_zero.mp hsub
  have hP3 : P.coeff 3 = 1 / 6 := by
    simp [P, coeff_X_pow]
  have hP2 : P.coeff 2 = -2 := by
    simp [P, coeff_X_pow]
    norm_num
  have hPdeg : P.natDegree = 3 := by
    apply le_antisymm
    · simp only [P]
      calc (C (1 / 6 : ℂ) * (X ^ 3 - C 12 * X ^ 2 + C 29 * X - C 6)).natDegree
          ≤ (X ^ 3 - C (12 : ℂ) * X ^ 2 + C (29 : ℂ) * X - C (6 : ℂ) : ℂ[X]).natDegree :=
            natDegree_C_mul_le _ _
        _ ≤ 3 := by compute_degree!
    · exact le_natDegree_of_ne_zero (by rw [hP3]; norm_num)
  have hfac_ne : (d0.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d0)
  have hc0 : c0 ≠ 0 := by
    intro hc
    have hQ0 : Q = 0 := by simp [Q, hc]
    rw [hPQ, hQ0, coeff_zero] at hP3
    norm_num at hP3
  have ha0 : a0 ≠ 0 := by
    intro ha
    have hQconst : Q.natDegree = 0 := by
      have hprodC : (∏ j ∈ Finset.range d0, (C a0 * X + C (b0 - (j : ℂ)))) =
          C (∏ j ∈ Finset.range d0, (b0 - (j : ℂ))) := by
        simp [ha, map_prod]
      simp only [Q, hprodC, ← C_mul, natDegree_C]
    rw [hPQ, hQconst] at hPdeg
    omega
  have hlin_ne : ∀ j : ℕ, (C a0 * X + C (b0 - (j : ℂ))) ≠ 0 := by
    intro j h0
    have := congrArg (fun p : ℂ[X] => p.coeff 1) h0
    simp at this
    exact ha0 this
  have hlin_deg : ∀ j : ℕ, (C a0 * X + C (b0 - (j : ℂ))).natDegree = 1 := by
    intro j
    apply le_antisymm
    · compute_degree!
    · exact le_natDegree_of_ne_zero (by simp [ha0])
  have hQdeg : Q.natDegree = d0 := by
    simp only [Q]
    rw [natDegree_C_mul (div_ne_zero hc0 hfac_ne)]
    rw [natDegree_prod _ _ (fun j _ => hlin_ne j)]
    simp_rw [hlin_deg]
    simp
  have hd0 : d0 = 3 := by
    rw [hPQ, hQdeg] at hPdeg
    exact hPdeg
  have hQ3 : Q = C (c0 * a0 ^ 3 / 6) * X ^ 3 +
      C (c0 * a0 ^ 2 * (3 * b0 - 3) / 6) * X ^ 2 +
      C (c0 * a0 * (3 * b0 ^ 2 - 6 * b0 + 2) / 6) * X +
      C (c0 * (b0 * (b0 - 1) * (b0 - 2)) / 6) := by
    simp only [Q, hd0, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have hfac3 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num
    rw [hfac3]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv,
      map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
    ring
  have hcoeff3 : (1 / 6 : ℂ) = c0 * a0 ^ 3 / 6 := by
    rw [← hP3, hPQ, hQ3]
    simp [coeff_X_pow]
  have hcoeff2 : (-2 : ℂ) = c0 * a0 ^ 2 * (3 * b0 - 3) / 6 := by
    rw [← hP2, hPQ, hQ3]
    simp [coeff_X_pow]
  have hca3 : c0 * a0 ^ 3 = 1 := by linear_combination -6 * hcoeff3
  have hca2 : c0 * a0 ^ 2 * (b0 - 1) = -4 := by linear_combination -2 * hcoeff2
  have hb1 : 4 * a0 + b0 - 1 = 0 := by
    have h1 : (c0 * a0 ^ 3) * (b0 - 1) = a0 * (c0 * a0 ^ 2 * (b0 - 1)) := by ring
    rw [hca3, hca2] at h1
    linear_combination h1
  have hev4 := congrArg (fun p : ℂ[X] => p.eval 4) hPQ
  have hP4 : P.eval 4 = -3 := by
    simp [P]
    norm_num
  have hQ4 : Q.eval 4 = 0 := by
    simp only [Q, hd0, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      eval_mul, eval_C, eval_add, eval_X]
    have hmid : a0 * 4 + (b0 - ((1 : ℕ) : ℂ)) = 0 := by
      push_cast
      linear_combination hb1
    rw [hmid]
    ring
  rw [hP4, hQ4] at hev4
  norm_num at hev4

/-! Part 3: The central trinomial sequence `T k = [X^k] (1 + sqrt 2 * X + X^2)^k` -/

noncomputable def Qpoly : ℝ[X] := 1 + C (Real.sqrt 2) * X + X ^ 2

noncomputable def T (k : ℕ) : ℝ := (Qpoly ^ k).coeff k

lemma Qpoly_coeff_nonneg (j : ℕ) : 0 ≤ Qpoly.coeff j := by
  unfold Qpoly
  rw [coeff_add, coeff_add, coeff_one, coeff_C_mul_X, coeff_X_pow]
  split_ifs <;> positivity

lemma Qpoly_pow_coeff_nonneg (k j : ℕ) : 0 ≤ (Qpoly ^ k).coeff j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (ih x.1) (Qpoly_coeff_nonneg x.2)

lemma Qpoly_coeff_one : Qpoly.coeff 1 = Real.sqrt 2 := by
  unfold Qpoly
  rw [coeff_add, coeff_add, coeff_one, coeff_C_mul_X, coeff_X_pow]
  norm_num

lemma T_ge_sqrt_two_pow (k : ℕ) : (Real.sqrt 2) ^ k ≤ T k := by
  induction k with
  | zero =>
    simp [T]
  | succ k ih =>
    unfold T
    conv_rhs => rw [pow_succ, coeff_mul]
    have hmem : (k, 1) ∈ Finset.HasAntidiagonal.antidiagonal (k + 1) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have hle : (Qpoly ^ k).coeff k * Qpoly.coeff 1 ≤
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), (Qpoly ^ k).coeff x.1 * Qpoly.coeff x.2 :=
      Finset.single_le_sum (fun x _ => mul_nonneg (Qpoly_pow_coeff_nonneg k x.1) (Qpoly_coeff_nonneg x.2)) hmem
    rw [Qpoly_coeff_one] at hle
    calc (Real.sqrt 2) ^ (k + 1) = (Real.sqrt 2) ^ k * Real.sqrt 2 := pow_succ _ _
      _ ≤ T k * Real.sqrt 2 := mul_le_mul_of_nonneg_right ih (Real.sqrt_nonneg 2)
      _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), (Qpoly ^ k).coeff x.1 * Qpoly.coeff x.2 := hle

lemma T_pos (k : ℕ) : 0 < T k :=
  lt_of_lt_of_le (pow_pos (Real.sqrt_pos.mpr (by norm_num)) k) (T_ge_sqrt_two_pow k)

lemma coeff_X_mul_deriv_sub (p : ℝ[X]) (n : ℕ) :
    (X * Polynomial.derivative p - C (n : ℝ) * p).coeff n = 0 := by
  rw [coeff_sub, coeff_C_mul]
  cases n with
  | zero =>
    simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma T_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * T (m + 2) =
      Real.sqrt 2 * (2 * (m : ℝ) + 3) * T (m + 1) + 2 * ((m + 1 : ℕ) : ℝ) * T m := by
  let F : ℝ[X] := (X ^ 2 - 1) * Qpoly ^ (m + 1)
  have hQderiv : Polynomial.derivative Qpoly = C (Real.sqrt 2) + 2 * X := by
    unfold Qpoly
    simp [derivative_add, derivative_mul, derivative_pow, map_ofNat]
  have hFderiv : Polynomial.derivative F =
      (2 * X) * Qpoly ^ (m + 1) +
        (X ^ 2 - 1) * (((m + 1 : ℕ) : ℝ[X]) * Qpoly ^ m * (C (Real.sqrt 2) + 2 * X)) := by
    simp only [F, derivative_mul, derivative_sub, derivative_pow, derivative_one, derivative_X,
      Nat.cast_ofNat, mul_one, sub_zero, Nat.add_sub_cancel, hQderiv, map_ofNat, map_natCast]
    ring
  have hsq : C (Real.sqrt 2) * C (Real.sqrt 2) = (2 : ℝ[X]) := by
    rw [← C_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  have hpoly : X * Polynomial.derivative F - C ((m + 2 : ℕ) : ℝ) * F =
      C ((m + 2 : ℕ) : ℝ) * Qpoly ^ (m + 2) -
      C (Real.sqrt 2 * (2 * (m : ℝ) + 3)) * X * Qpoly ^ (m + 1) -
      C (2 * ((m + 1 : ℕ) : ℝ)) * X ^ 2 * Qpoly ^ m := by
    rw [hFderiv]
    have hpow2 : Qpoly ^ (m + 2) = Qpoly ^ m * Qpoly * Qpoly := by ring
    have hpow1 : Qpoly ^ (m + 1) = Qpoly ^ m * Qpoly := by ring
    simp only [F, hpow2, hpow1]
    have hcm2 : C ((m + 2 : ℕ) : ℝ) = ((m : ℝ[X]) + 2) := by
      rw [map_natCast]
      push_cast
      rfl
    have hcm1 : ((m + 1 : ℕ) : ℝ[X]) = (m : ℝ[X]) + 1 := by
      push_cast
      rfl
    have hcm1' : C (2 * ((m + 1 : ℕ) : ℝ)) = 2 * ((m : ℝ[X]) + 1) := by
      rw [map_mul, map_ofNat, map_natCast]
      push_cast
      rfl
    have hcsqrt : C (Real.sqrt 2 * (2 * (m : ℝ) + 3)) = C (Real.sqrt 2) * (2 * (m : ℝ[X]) + 3) := by
      rw [C_mul, map_add, map_mul, map_ofNat, map_natCast, map_ofNat]
    rw [hcm2, hcm1, hcm1', hcsqrt]
    have hinner :
        X * (2 * X * Qpoly + (X ^ 2 - 1) * (((m : ℝ[X]) + 1) * (C (Real.sqrt 2) + 2 * X))) -
          ((m : ℝ[X]) + 2) * ((X ^ 2 - 1) * Qpoly) =
        ((m : ℝ[X]) + 2) * (Qpoly * Qpoly) -
          C (Real.sqrt 2) * (2 * (m : ℝ[X]) + 3) * X * Qpoly -
          2 * ((m : ℝ[X]) + 1) * X ^ 2 := by
      unfold Qpoly
      linear_combination (-((m : ℝ[X]) + 2) * X ^ 2 + (2 * (m : ℝ[X]) + 3) * X ^ 2) * hsq
    calc X * (2 * X * (Qpoly ^ m * Qpoly) +
            (X ^ 2 - 1) * (((m : ℝ[X]) + 1) * Qpoly ^ m * (C (Real.sqrt 2) + 2 * X))) -
          ((m : ℝ[X]) + 2) * ((X ^ 2 - 1) * (Qpoly ^ m * Qpoly))
        = Qpoly ^ m * (X * (2 * X * Qpoly + (X ^ 2 - 1) * (((m : ℝ[X]) + 1) * (C (Real.sqrt 2) + 2 * X))) -
            ((m : ℝ[X]) + 2) * ((X ^ 2 - 1) * Qpoly)) := by ring
      _ = Qpoly ^ m * (((m : ℝ[X]) + 2) * (Qpoly * Qpoly) -
            C (Real.sqrt 2) * (2 * (m : ℝ[X]) + 3) * X * Qpoly -
            2 * ((m : ℝ[X]) + 1) * X ^ 2) := by rw [hinner]
      _ = ((m : ℝ[X]) + 2) * (Qpoly ^ m * Qpoly * Qpoly) -
            C (Real.sqrt 2) * (2 * (m : ℝ[X]) + 3) * X * (Qpoly ^ m * Qpoly) -
            2 * ((m : ℝ[X]) + 1) * X ^ 2 * Qpoly ^ m := by ring
  have hzero := coeff_X_mul_deriv_sub F (m + 2)
  rw [hpoly] at hzero
  have hc1 : (C ((m + 2 : ℕ) : ℝ) * Qpoly ^ (m + 2)).coeff (m + 2) =
      ((m + 2 : ℕ) : ℝ) * T (m + 2) := by
    rw [coeff_C_mul]
    rfl
  have hc2 : (C (Real.sqrt 2 * (2 * (m : ℝ) + 3)) * X * Qpoly ^ (m + 1)).coeff (m + 2) =
      Real.sqrt 2 * (2 * (m : ℝ) + 3) * T (m + 1) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    rfl
  have hc3 : (C (2 * ((m + 1 : ℕ) : ℝ)) * X ^ 2 * Qpoly ^ m).coeff (m + 2) =
      2 * ((m + 1 : ℕ) : ℝ) * T m := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul]
    rfl
  rw [coeff_sub, coeff_sub, hc1, hc2, hc3] at hzero
  linarith

lemma T_ratio_tendsto :
    Tendsto (fun k => T (k + 1) / T k) atTop (nhds (2 + Real.sqrt 2)) := by
  let r : ℕ → ℝ := fun k => T (k + 1) / T k
  let L : ℝ := 2 + Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hL_gt3 : (3 : ℝ) < L := by
    dsimp [L]
    linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL_eq : L = 2 * Real.sqrt 2 + 2 / L := by
    have hLne : L ≠ 0 := ne_of_gt hL_pos
    field_simp [hLne]
    dsimp [L]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => div_pos (T_pos (k + 1)) (T_pos k)
  have hr_rec : ∀ k : ℕ,
      r (k + 1) = Real.sqrt 2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) +
        2 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * r k) := by
    intro k
    have hTk : T k ≠ 0 := ne_of_gt (T_pos k)
    have hTk1 : T (k + 1) ≠ 0 := ne_of_gt (T_pos (k + 1))
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hrec := T_rec k
    push_cast at hrec
    dsimp [r]
    field_simp [hTk, hTk1, hk2]
    linarith
  have hr_ge2 : ∀ k : ℕ, 2 ≤ r (k + 1) := by
    intro k
    rw [hr_rec k]
    have hterm2 : 0 ≤ 2 * ((k : ℝ) + 1) / (((k : ℝ) + 2) * r k) := by
      have := hr_pos k
      positivity
    have hfrac : (3 : ℝ) / 2 ≤ (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h2le : (2 : ℝ) ≤ Real.sqrt 2 * (3 / 2) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hterm1 : (2 : ℝ) ≤ Real.sqrt 2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) := by
      calc (2 : ℝ) ≤ Real.sqrt 2 * (3 / 2) := h2le
        _ ≤ Real.sqrt 2 * ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hfrac (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) := by ring
    linarith
  have hstep : ∀ k : ℕ, 1 ≤ k →
      |r (k + 1) - L| ≤ 3 / ((k : ℝ) + 2) + (1 / 3 : ℝ) * |r k - L| := by
    intro k hk
    have hrk2 : 2 ≤ r k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact hr_ge2 j
    have hrk_pos : 0 < r k := by linarith
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff : r (k + 1) - L =
        -((Real.sqrt 2 + 2 / r k) / ((k : ℝ) + 2)) + (2 / (L * r k)) * (L - r k) := by
      rw [hr_rec k]
      have hLne : L ≠ 0 := ne_of_gt hL_pos
      have hrne : r k ≠ 0 := ne_of_gt hrk_pos
      have hk2ne : ((k : ℝ) + 2) ≠ 0 := ne_of_gt hk2_pos
      have hL_sq : L ^ 2 = 2 * Real.sqrt 2 * L + 2 := by
        dsimp [L]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      field_simp [hLne, hrne, hk2ne]
      linear_combination -((k : ℝ) + 2) * r k * hL_sq
    rw [hdiff]
    have htri := abs_add_le (-((Real.sqrt 2 + 2 / r k) / ((k : ℝ) + 2))) ((2 / (L * r k)) * (L - r k))
    have hb1 : |-((Real.sqrt 2 + 2 / r k) / ((k : ℝ) + 2))| ≤ 3 / ((k : ℝ) + 2) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have hdiv1 : 2 / r k ≤ 1 := by
        rw [div_le_one hrk_pos]
        exact hrk2
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hk2_pos)
    have hb2 : |(2 / (L * r k)) * (L - r k)| ≤ (1 / 3 : ℝ) * |r k - L| := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [div_le_div_iff₀ (mul_pos hL_pos hrk_pos) (by norm_num)]
      nlinarith
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (6 / ε)
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have hN_err : 3 / ((N : ℝ) + 2) ≤ ε / 2 := by
    have hN0_le : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N0 1)
    have hgt : 6 / ε < (N : ℝ) + 2 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : 6 < ((N : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp hgt
    linarith
  have hind : ∀ j : ℕ, |r (N + j) - L| ≤ (3 / 4) * ε + (1 / 3 : ℝ) ^ j * |r N - L| := by
    intro j
    induction j with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have hNj : 1 ≤ N + j := by omega
      have hs := hstep (N + j) hNj
      have hfrac : 3 / (((N + j : ℕ) : ℝ) + 2) ≤ 3 / ((N : ℝ) + 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        push_cast
        linarith
      have hadd : N + (j + 1) = (N + j) + 1 := by omega
      rw [hadd]
      calc |r (N + j + 1) - L|
          ≤ 3 / (((N + j : ℕ) : ℝ) + 2) + (1 / 3 : ℝ) * |r (N + j) - L| := hs
        _ ≤ ε / 2 + (1 / 3 : ℝ) * ((3 / 4) * ε + (1 / 3 : ℝ) ^ j * |r N - L|) := by linarith
        _ = (3 / 4) * ε + (1 / 3 : ℝ) ^ (j + 1) * |r N - L| := by ring
  have hpow0 : Tendsto (fun j : ℕ => (1 / 3 : ℝ) ^ j * |r N - L|) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
    simpa using h1.mul_const |r N - L|
  rw [Metric.tendsto_atTop] at hpow0
  obtain ⟨J, hJ⟩ := hpow0 (ε / 4) (by linarith)
  refine ⟨N + J, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hkj : k = N + (k - N) := by omega
  rw [hkj]
  have h1 := hind (k - N)
  have h2 := hJ (k - N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

/-! Part 4: Diagonal identity `altEvenCoeff (2k) k k = ((zeta^k + zetaBar^k) / 2) * T k` -/

noncomputable def zeta : ℂ := (1 + I) / ((Real.sqrt 2 : ℝ) : ℂ)
noncomputable def zetaBar : ℂ := (1 - I) / ((Real.sqrt 2 : ℝ) : ℂ)

lemma sqrt2_complex_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sqrt2_complex_ne : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

lemma zeta_sq : zeta ^ 2 = I := by
  unfold zeta
  rw [div_pow, sqrt2_complex_sq]
  have h : (1 + I) ^ 2 = 2 * I := by
    calc (1 + I) ^ 2 = 1 + 2 * I + I ^ 2 := by ring
      _ = 1 + 2 * I + (-1) := by rw [Complex.I_sq]
      _ = 2 * I := by ring
  rw [h]
  ring

lemma zetaBar_sq : zetaBar ^ 2 = -I := by
  unfold zetaBar
  rw [div_pow, sqrt2_complex_sq]
  have h : (1 - I) ^ 2 = -(2 * I) := by
    calc (1 - I) ^ 2 = 1 - 2 * I + I ^ 2 := by ring
      _ = 1 - 2 * I + (-1) := by rw [Complex.I_sq]
      _ = -(2 * I) := by ring
  rw [h]
  ring

lemma zeta_pow_four : zeta ^ 4 = -1 := by
  calc zeta ^ 4 = (zeta ^ 2) ^ 2 := by ring
    _ = I ^ 2 := by rw [zeta_sq]
    _ = -1 := Complex.I_sq

lemma zetaBar_pow_four : zetaBar ^ 4 = -1 := by
  calc zetaBar ^ 4 = (zetaBar ^ 2) ^ 2 := by ring
    _ = (-I) ^ 2 := by rw [zetaBar_sq]
    _ = I ^ 2 := by ring
    _ = -1 := Complex.I_sq

lemma zeta_mul_sqrt2 : (((Real.sqrt 2 : ℝ) : ℂ)) * zeta = 1 + I := by
  unfold zeta
  exact mul_div_cancel₀ _ sqrt2_complex_ne

lemma zetaBar_mul_sqrt2 : (((Real.sqrt 2 : ℝ) : ℂ)) * zetaBar = 1 - I := by
  unfold zetaBar
  exact mul_div_cancel₀ _ sqrt2_complex_ne

lemma coeff_comp_C_mul_X (p : ℂ[X]) (c : ℂ) (n : ℕ) :
    (p.comp (C c * X)).coeff n = c ^ n * p.coeff n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff]
  have hterm : ∀ i ∈ p.support, (C (p.coeff i) * (C c * X) ^ i).coeff n =
      if n = i then p.coeff i * c ^ i else 0 := by
    intro i _
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp [mul_comm]
    · intro i _ hin
      rw [if_neg (Ne.symm hin)]
    · intro h
      exact False.elim (h hn)
  · rw [Polynomial.mem_support_iff, not_not] at hn
    rw [hn, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : n ≠ i := fun heq => by
      subst heq
      rw [Polynomial.mem_support_iff] at hi
      exact hi hn
    rw [if_neg hin]

lemma altEvenCoeff_diag (k : ℕ) :
    altEvenCoeff (2 * k) k k = ((zeta ^ k + zetaBar ^ k) / 2) * (T k : ℂ) := by
  unfold altEvenCoeff
  have hsub : 2 * k - k = k := by omega
  rw [hsub]
  have hsplit : C (1 / 2 : ℂ) * ((1 + C I * X) ^ k + (1 - C I * X) ^ k) * (1 + X) ^ k =
      C (1 / 2 : ℂ) * (((1 + C I * X) * (1 + X)) ^ k + ((1 - C I * X) * (1 + X)) ^ k) := by
    rw [mul_pow, mul_pow]
    ring
  rw [hsplit, coeff_C_mul, coeff_add]
  let Qc : ℂ[X] := Qpoly.map Complex.ofRealHom
  have hQc : Qc = 1 + C ((Real.sqrt 2 : ℝ) : ℂ) * X + X ^ 2 := by
    simp [Qc, Qpoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hpos : (1 + C I * X) * (1 + X) = Qc.comp (C zeta * X) := by
    rw [hQc, add_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, pow_comp, X_comp]
    rw [← mul_assoc, ← C_mul, zeta_mul_sqrt2, mul_pow, ← C_pow, zeta_sq]
    have h1I : C (1 + I : ℂ) = 1 + C I := by rw [map_add, map_one]
    rw [h1I]
    ring
  have hneg : (1 - C I * X) * (1 + X) = Qc.comp (C zetaBar * X) := by
    rw [hQc, add_comp, add_comp, one_comp, mul_comp, C_comp, X_comp, pow_comp, X_comp]
    rw [← mul_assoc, ← C_mul, zetaBar_mul_sqrt2, mul_pow, ← C_pow, zetaBar_sq]
    have h1I : C (1 - I : ℂ) = 1 - C I := by rw [map_sub, map_one]
    have hmI : C (-I : ℂ) = -C I := map_neg C I
    rw [h1I, hmI]
    ring
  have hTcoeff : (Qc ^ k).coeff k = (T k : ℂ) := by
    have hmap : Qc ^ k = (Qpoly ^ k).map Complex.ofRealHom := by
      simp [Qc, Polynomial.map_pow]
    rw [hmap, Polynomial.coeff_map]
    rfl
  rw [hpos, hneg, ← Polynomial.pow_comp, ← Polynomial.pow_comp,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X, hTcoeff]
  ring

lemma zeta_sum_step_four (k s : ℕ) :
    zeta ^ (k + 4 * s) + zetaBar ^ (k + 4 * s) =
      (-1 : ℂ) ^ s * (zeta ^ k + zetaBar ^ k) := by
  rw [pow_add, pow_add, pow_mul, pow_mul, zeta_pow_four, zetaBar_pow_four]
  ring

lemma zeta_sum_eq_zero_iff (k : ℕ) :
    zeta ^ k + zetaBar ^ k = 0 ↔ k % 4 = 2 := by
  have hk : k = k % 4 + 4 * (k / 4) := by omega
  conv_lhs => rw [hk, zeta_sum_step_four]
  have hsign : ((-1 : ℂ) ^ (k / 4)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_eq_zero, or_iff_right hsign]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  constructor
  · intro h0
    interval_cases hmod : k % 4
    · simp at h0
    · simp only [pow_one] at h0
      have h1 : zeta + zetaBar = 2 / ((Real.sqrt 2 : ℝ) : ℂ) := by
        unfold zeta zetaBar
        ring
      rw [h1] at h0
      have hne : (2 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := div_ne_zero (by norm_num) sqrt2_complex_ne
      exact False.elim (hne h0)
    · rfl
    · have h3 : zeta ^ 3 + zetaBar ^ 3 = -(2 / ((Real.sqrt 2 : ℝ) : ℂ)) := by
        have hz3 : zeta ^ 3 = zeta ^ 2 * zeta := by ring
        have hzb3 : zetaBar ^ 3 = zetaBar ^ 2 * zetaBar := by ring
        rw [hz3, hzb3, zeta_sq, zetaBar_sq]
        unfold zeta zetaBar
        have hI : I * (1 + I) + (-I) * (1 - I) = -2 := by
          calc I * (1 + I) + (-I) * (1 - I) = 2 * I ^ 2 := by ring
            _ = 2 * (-1) := by rw [Complex.I_sq]
            _ = -2 := by ring
        calc I * ((1 + I) / ((Real.sqrt 2 : ℝ) : ℂ)) +
              (-I) * ((1 - I) / ((Real.sqrt 2 : ℝ) : ℂ))
            = (I * (1 + I) + (-I) * (1 - I)) / ((Real.sqrt 2 : ℝ) : ℂ) := by ring
          _ = -2 / ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hI]
          _ = -(2 / ((Real.sqrt 2 : ℝ) : ℂ)) := by ring
      rw [h3] at h0
      have hne : -((2 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (by norm_num) sqrt2_complex_ne)
      exact False.elim (hne h0)
  · intro h2
    rw [h2, zeta_sq, zetaBar_sq]
    ring

lemma altEvenSum_diag_eq_zero_iff (k : ℕ) :
    altEvenSum (2 * k) k k = 0 ↔ k % 4 = 2 := by
  have h1 := altEvenCoeff_eq_altEvenSum (2 * k) k k
  rw [altEvenCoeff_diag] at h1
  have hTne : ((T k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (T_pos k))
  constructor
  · intro hz
    rw [hz, Int.cast_zero] at h1
    have h2 : (zeta ^ k + zetaBar ^ k) / 2 = 0 := (mul_eq_zero.mp h1).resolve_right hTne
    have h3 : zeta ^ k + zetaBar ^ k = 0 := by linear_combination 2 * h2
    exact (zeta_sum_eq_zero_iff k).mp h3
  · intro hm2
    have h3 : zeta ^ k + zetaBar ^ k = 0 := (zeta_sum_eq_zero_iff k).mpr hm2
    rw [h3, zero_div, zero_mul] at h1
    exact Int.cast_eq_zero.mp h1.symm

lemma altEvenSum_diag_step_four (k s : ℕ) (hk : k % 4 ≠ 2) :
    (altEvenSum (2 * (k + 4 * s)) (k + 4 * s) (k + 4 * s) : ℝ) / (altEvenSum (2 * k) k k : ℝ) =
      (-1 : ℝ) ^ s * (T (k + 4 * s) / T k) := by
  have h1 := altEvenCoeff_eq_altEvenSum (2 * k) k k
  have h2 := altEvenCoeff_eq_altEvenSum (2 * (k + 4 * s)) (k + 4 * s) (k + 4 * s)
  rw [altEvenCoeff_diag] at h1 h2
  have hrel : (altEvenSum (2 * (k + 4 * s)) (k + 4 * s) (k + 4 * s) : ℂ) * (T k : ℂ) =
      (-1 : ℂ) ^ s * (altEvenSum (2 * k) k k : ℂ) * (T (k + 4 * s) : ℂ) := by
    rw [← h1, ← h2, zeta_sum_step_four]
    ring
  have hre := congrArg Complex.re hrel
  have hpow_re : ((-1 : ℂ) ^ s).re = (-1 : ℝ) ^ s := by
    have h : ((-1 : ℂ) ^ s) = (((-1 : ℝ) ^ s : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, ofReal_re]
  have hre' : (altEvenSum (2 * (k + 4 * s)) (k + 4 * s) (k + 4 * s) : ℝ) * T k =
      (-1 : ℝ) ^ s * (altEvenSum (2 * k) k k : ℝ) * T (k + 4 * s) := by
    simpa [mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, hpow_re] using hre
  have hTk : T k ≠ 0 := ne_of_gt (T_pos k)
  have hSk : (altEvenSum (2 * k) k k : ℝ) ≠ 0 := by
    intro h0
    have h0' : altEvenSum (2 * k) k k = 0 := Int.cast_eq_zero.mp h0
    exact hk ((altEvenSum_diag_eq_zero_iff k).mp h0')
  field_simp [hTk, hSk]
  linarith

/-! Part 5: Descent from `ℂ[X]` to `ℚ[X]`, irrationality, and non-hypergeometricity -/

noncomputable def mapLin (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) : ℚ[X] :=
  ∑ j ∈ p.support, Polynomial.monomial j (φ (p.coeff j))

lemma mapLin_coeff (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) (j : ℕ) :
    (mapLin φ p).coeff j = φ (p.coeff j) := by
  unfold mapLin
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg hij]
    · intro h
      exact False.elim (h hj)
  · rw [Polynomial.mem_support_iff, not_not] at hj
    rw [hj, map_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun heq => by
      subst heq
      rw [Polynomial.mem_support_iff] at hi
      exact hi hj
    rw [if_neg hij]

lemma mapLin_eval_mul (φ : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) (q r : ℚ) :
    (mapLin φ p).eval q * r = φ (p.eval (q : ℂ) * (r : ℂ)) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have h1 : φ (p.eval (q : ℂ) * (r : ℂ)) =
      ∑ j ∈ p.support, φ (p.coeff j) * (q ^ j * r) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsmul : p.coeff j * (q : ℂ) ^ j * (r : ℂ) = (q ^ j * r) • p.coeff j := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  rw [h1]
  have hsupp : (mapLin φ p).support ⊆ p.support := by
    intro j hj
    rw [Polynomial.mem_support_iff, mapLin_coeff] at hj
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hj
    exact hj rfl
  rw [Finset.sum_mul]
  rw [Finset.sum_subset hsupp]
  · apply Finset.sum_congr rfl
    intro j _
    rw [mapLin_coeff]
    ring
  · intro j _ hj
    rw [Polynomial.mem_support_iff, not_not] at hj
    simp [hj]

lemma exists_rat_linear_ne_zero (z : ℂ) (hz : z ≠ 0) :
    ∃ φ : ℂ →ₗ[ℚ] ℚ, φ z ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hne : b.repr z ≠ 0 := fun h => hz (b.repr.injective (by simpa using h))
  have hex : ∃ i, b.repr z i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact hall i
  rcases hex with ⟨i, hi⟩
  exact ⟨b.coord i, hi⟩

lemma descent_to_rat (f : ℕ → ℤ) (P Q : ℂ[X]) (M : ℕ) (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (hrec : ∀ m ≥ M, P.eval (m : ℂ) * (f (m + 1) : ℂ) = Q.eval (m : ℂ) * (f m : ℂ)) :
    ∃ P0 Q0 : ℚ[X], (P0 ≠ 0 ∨ Q0 ≠ 0) ∧
      ∀ m ≥ M, P0.eval (m : ℚ) * (f (m + 1) : ℚ) = Q0.eval (m : ℚ) * (f m : ℚ) := by
  have hex : ∃ φ : ℂ →ₗ[ℚ] ℚ, mapLin φ P ≠ 0 ∨ mapLin φ Q ≠ 0 := by
    rcases hPQ with hP | hQ
    · have hexj : ∃ j, P.coeff j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hP (Polynomial.ext (fun j => by simp [hall j]))
      rcases hexj with ⟨j, hj⟩
      rcases exists_rat_linear_ne_zero (P.coeff j) hj with ⟨φ, hφ⟩
      refine ⟨φ, Or.inl ?_⟩
      intro h0
      have := congrArg (fun p : ℚ[X] => p.coeff j) h0
      rw [mapLin_coeff, coeff_zero] at this
      exact hφ this
    · have hexj : ∃ j, Q.coeff j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hQ (Polynomial.ext (fun j => by simp [hall j]))
      rcases hexj with ⟨j, hj⟩
      rcases exists_rat_linear_ne_zero (Q.coeff j) hj with ⟨φ, hφ⟩
      refine ⟨φ, Or.inr ?_⟩
      intro h0
      have := congrArg (fun p : ℚ[X] => p.coeff j) h0
      rw [mapLin_coeff, coeff_zero] at this
      exact hφ this
  rcases hex with ⟨φ, hφ⟩
  refine ⟨mapLin φ P, mapLin φ Q, hφ, fun m hm => ?_⟩
  have hL := mapLin_eval_mul φ P (m : ℚ) (f (m + 1) : ℚ)
  have hR := mapLin_eval_mul φ Q (m : ℚ) (f m : ℚ)
  push_cast at hL hR
  rw [hL, hR, hrec m hm]

lemma two_add_sqrt_two_pow_four_mul_form (s : ℕ) (hs : 1 ≤ s) :
    ∃ a b : ℕ, 1 ≤ b ∧ (2 + Real.sqrt 2) ^ (4 * s) = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  have hbase : (2 + Real.sqrt 2) ^ 4 = (68 : ℝ) + 48 * Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 + Real.sqrt 2) ^ 4
        = (4 + 4 * Real.sqrt 2 + Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = (6 + 4 * Real.sqrt 2) ^ 2 := by rw [hsq]; ring
      _ = 36 + 48 * Real.sqrt 2 + 16 * Real.sqrt 2 ^ 2 := by ring
      _ = 68 + 48 * Real.sqrt 2 := by rw [hsq]; ring
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction t with
  | zero =>
    exact ⟨68, 48, by omega, by simpa using hbase⟩
  | succ t ih =>
    rcases ih (by omega) with ⟨a, b, hb, hab⟩
    refine ⟨68 * a + 96 * b, 48 * a + 68 * b, by omega, ?_⟩
    have hpow : 4 * (t + 1 + 1) = 4 * (t + 1) + 4 := by ring
    rw [hpow, pow_add, hab, hbase]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    linear_combination (48 * (b : ℝ)) * hsq

lemma irrational_signed_two_add_sqrt_two_pow_four_mul (s : ℕ) (hs : 1 ≤ s) :
    Irrational ((-1 : ℝ) ^ s * (2 + Real.sqrt 2) ^ (4 * s)) := by
  rcases two_add_sqrt_two_pow_four_mul_form s hs with ⟨a, b, hb, hab⟩
  have hirr : Irrational ((2 + Real.sqrt 2) ^ (4 * s)) := by
    rw [hab]
    have hbne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : Irrational ((b : ℚ) * Real.sqrt 2) := irrational_sqrt_two.ratCast_mul hbne
    have h2 : Irrational ((a : ℚ) + (b : ℚ) * Real.sqrt 2) := h1.ratCast_add (a : ℚ)
    simpa using h2
  rcases Nat.even_or_odd s with hev | hodd
  · rw [hev.neg_one_pow, one_mul]
    exact hirr
  · rw [hodd.neg_one_pow, neg_one_mul]
    exact hirr.neg

lemma rat_poly_div_pow_tendsto (R : ℚ[X]) (_hR : R ≠ 0) :
    Tendsto (fun m : ℕ => ((R.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ R.natDegree)
      atTop (nhds (R.leadingCoeff : ℝ)) := by
  set d := R.natDegree
  have hev : ∀ᶠ m : ℕ in atTop,
      ((R.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ d =
        (R.coeff d : ℝ) +
          ∑ i ∈ Finset.range d, (R.coeff i : ℝ) * (((m : ℝ) ^ (d - i))⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d hmpos
    have heval : ((R.eval (m : ℚ) : ℚ) : ℝ) =
        ∑ i ∈ Finset.range (d + 1), (R.coeff i : ℝ) * (m : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    rw [heval, Finset.sum_range_succ, add_comm, add_div, mul_div_cancel_right₀ _ hmd,
        Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow : (m : ℝ) ^ d = (m : ℝ) ^ i * (m : ℝ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    rw [hpow]
    have hmi : (m : ℝ) ^ i ≠ 0 := pow_ne_zero i hmpos
    have hmdi : (m : ℝ) ^ (d - i) ≠ 0 := pow_ne_zero (d - i) hmpos
    field_simp [hmi, hmdi]
  have hlim : Tendsto (fun m : ℕ => (R.coeff d : ℝ) +
        ∑ i ∈ Finset.range d, (R.coeff i : ℝ) * (((m : ℝ) ^ (d - i))⁻¹))
      atTop (nhds ((R.coeff d : ℝ) + ∑ _i ∈ Finset.range d, (0 : ℝ))) := by
    apply Tendsto.const_add
    apply tendsto_finsetSum
    intro i hi
    rw [Finset.mem_range] at hi
    have hsub_pos : d - i ≠ 0 := by omega
    have hinv : Tendsto (fun m : ℕ => ((m : ℝ) ^ (d - i))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hsub_pos).comp tendsto_natCast_atTop_atTop)
    simpa using hinv.const_mul (R.coeff i : ℝ)
  rw [Finset.sum_const_zero, add_zero] at hlim
  have hlead : (R.coeff d : ℝ) = (R.leadingCoeff : ℝ) := rfl
  rw [hlead] at hlim
  exact hlim.congr' (hev.mono (fun _ h => h.symm))

lemma rat_poly_rec_irrational_absurd (P0 Q0 : ℚ[X]) (hP : P0 ≠ 0) (hQ : Q0 ≠ 0)
    (a : ℕ → ℝ) (M : ℕ) (L : ℝ) (hL : Irrational L)
    (ha_ne : ∀ m, a m ≠ 0)
    (hrec : ∀ m ≥ M, ((P0.eval (m : ℚ) : ℚ) : ℝ) * a (m + 1) =
      ((Q0.eval (m : ℚ) : ℚ) : ℝ) * a m)
    (hlim : Tendsto (fun m => a (m + 1) / a m) atTop (nhds L)) : False := by
  set p := P0.natDegree
  set q := Q0.natDegree
  have hPlc : (P0.leadingCoeff : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hQlc : (Q0.leadingCoeff : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  have hPlim := rat_poly_div_pow_tendsto P0 hP
  have hQlim := rat_poly_div_pow_tendsto Q0 hQ
  have hP_ev_ne : ∀ᶠ m : ℕ in atTop, ((P0.eval (m : ℚ) : ℚ) : ℝ) ≠ 0 := by
    have h1 := hPlim.eventually_ne hPlc
    filter_upwards [h1, eventually_ge_atTop 1] with m hm hm1
    intro h0
    rw [h0, zero_div] at hm
    exact hm rfl
  have hratio_ev : ∀ᶠ m : ℕ in atTop,
      a (m + 1) / a m = ((Q0.eval (m : ℚ) : ℚ) : ℝ) / ((P0.eval (m : ℚ) : ℚ) : ℝ) := by
    filter_upwards [hP_ev_ne, eventually_ge_atTop M] with m hPm hmM
    have h := hrec m hmM
    have ham : a m ≠ 0 := ha_ne m
    field_simp [hPm, ham]
    linarith
  have hdiv_lim : Tendsto
      (fun m : ℕ => (((Q0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ q) /
        (((P0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ p))
      atTop (nhds ((Q0.leadingCoeff : ℝ) / (P0.leadingCoeff : ℝ))) :=
    hQlim.div hPlim hPlc
  rcases lt_trichotomy q p with hqp | hqp | hpq
  · have hinv : Tendsto (fun m : ℕ => ((m : ℝ) ^ (p - q))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun m : ℕ =>
        ((((Q0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ q) /
          (((P0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ p)) * ((m : ℝ) ^ (p - q))⁻¹)
        atTop (nhds (((Q0.leadingCoeff : ℝ) / (P0.leadingCoeff : ℝ)) * 0)) :=
      hdiv_lim.mul hinv
    rw [mul_zero] at hmul
    have hcongr : ∀ᶠ m : ℕ in atTop,
        ((((Q0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ q) /
          (((P0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ p)) * ((m : ℝ) ^ (p - q))⁻¹ =
        a (m + 1) / a m := by
      filter_upwards [hratio_ev, eventually_ge_atTop 1] with m hm hm1
      rw [hm]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (m : ℝ) ^ p = (m : ℝ) ^ q * (m : ℝ) ^ (p - q) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hqp)]
      rw [hpow]
      have hq0 : (m : ℝ) ^ q ≠ 0 := pow_ne_zero q hm0
      have hpq0 : (m : ℝ) ^ (p - q) ≠ 0 := pow_ne_zero (p - q) hm0
      field_simp [hq0, hpq0]
    have hL0 : L = 0 := tendsto_nhds_unique hlim (hmul.congr' hcongr)
    rw [hL0] at hL
    exact hL ⟨0, by norm_num⟩
  · have hcongr : ∀ᶠ m : ℕ in atTop,
        (((Q0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ q) /
          (((P0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ p) =
        a (m + 1) / a m := by
      filter_upwards [hratio_ev, eventually_ge_atTop 1] with m hm hm1
      rw [hm, hqp]
      have hm0 : (m : ℝ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hm0]
    have hLeq : L = (Q0.leadingCoeff : ℝ) / (P0.leadingCoeff : ℝ) :=
      tendsto_nhds_unique hlim (hdiv_lim.congr' hcongr)
    rw [hLeq] at hL
    exact hL ⟨Q0.leadingCoeff / P0.leadingCoeff, by push_cast; rfl⟩
  · have hinv : Tendsto (fun m : ℕ => ((m : ℝ) ^ (q - p))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have hmul : Tendsto (fun m : ℕ => (a (m + 1) / a m) * ((m : ℝ) ^ (q - p))⁻¹)
        atTop (nhds (L * 0)) := hlim.mul hinv
    rw [mul_zero] at hmul
    have hcongr : ∀ᶠ m : ℕ in atTop,
        (a (m + 1) / a m) * ((m : ℝ) ^ (q - p))⁻¹ =
        (((Q0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ q) /
          (((P0.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ) ^ p) := by
      filter_upwards [hratio_ev, eventually_ge_atTop 1] with m hm hm1
      rw [hm]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (m : ℝ) ^ q = (m : ℝ) ^ p * (m : ℝ) ^ (q - p) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hpq)]
      rw [hpow]
      have hp0 : (m : ℝ) ^ p ≠ 0 := pow_ne_zero p hm0
      have hqp0 : (m : ℝ) ^ (q - p) ≠ 0 := pow_ne_zero (q - p) hm0
      field_simp [hp0, hqp0]
    have h0eq : (0 : ℝ) = (Q0.leadingCoeff : ℝ) / (P0.leadingCoeff : ℝ) :=
      tendsto_nhds_unique (hmul.congr' hcongr) hdiv_lim
    exact div_ne_zero hQlc hPlc h0eq.symm

lemma T_telescope (a step : ℕ) :
    T (a + step) / T a = ∏ j ∈ Finset.range step, (T (a + j + 1) / T (a + j)) := by
  induction step with
  | zero =>
    simp [div_self (ne_of_gt (T_pos a))]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h1 : a + (t + 1) = a + t + 1 := by omega
    rw [h1]
    have hTa : T a ≠ 0 := ne_of_gt (T_pos a)
    have hTat : T (a + t) ≠ 0 := ne_of_gt (T_pos (a + t))
    field_simp [hTa, hTat]

lemma T_step_ratio_tendsto (step r : ℕ) (hstep : 1 ≤ step) :
    Tendsto (fun m : ℕ => T (step * m + r + step) / T (step * m + r))
      atTop (nhds ((2 + Real.sqrt 2) ^ step)) := by
  have hfn : (fun m : ℕ => T (step * m + r + step) / T (step * m + r)) =
      fun m : ℕ => ∏ j ∈ Finset.range step, (T (step * m + r + j + 1) / T (step * m + r + j)) := by
    ext m
    exact T_telescope (step * m + r) step
  rw [hfn]
  have hlim : Tendsto
      (fun m : ℕ => ∏ j ∈ Finset.range step, (T (step * m + r + j + 1) / T (step * m + r + j)))
      atTop (nhds (∏ _j ∈ Finset.range step, (2 + Real.sqrt 2))) := by
    apply tendsto_finsetProd
    intro j _
    have hidx : Tendsto (fun m : ℕ => step * m + r + j) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun m hm => ?_⟩
      nlinarith
    exact T_ratio_tendsto.comp hidx
  simpa [Finset.prod_const, Finset.card_range] using hlim

lemma comp_two_X_add_ne_zero (R : ℚ[X]) (hR : R ≠ 0) (c : ℕ) :
    R.comp (C 2 * X + C (c : ℚ)) ≠ 0 := by
  intro h0
  apply hR
  apply poly_eq_zero_of_infinite_nat_roots R
  intro N
  refine ⟨2 * N + c, by omega, ?_⟩
  have h1 := congrArg (fun p : ℚ[X] => p.eval (N : ℚ)) h0
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_zero] at h1
  push_cast
  exact h1

lemma no_hypergeometric_step_four_mul (s r : ℕ) (hs : 1 ≤ s) (hr : r % 4 ≠ 2)
    (P0 Q0 : ℚ[X]) (M : ℕ) (hPQ : P0 ≠ 0 ∨ Q0 ≠ 0)
    (hrec : ∀ m ≥ M,
      P0.eval (m : ℚ) * (altEvenSum (2 * (4 * s * (m + 1) + r)) (4 * s * (m + 1) + r) (4 * s * (m + 1) + r) : ℚ) =
      Q0.eval (m : ℚ) * (altEvenSum (2 * (4 * s * m + r)) (4 * s * m + r) (4 * s * m + r) : ℚ)) :
    False := by
  let a : ℕ → ℝ := fun m => (altEvenSum (2 * (4 * s * m + r)) (4 * s * m + r) (4 * s * m + r) : ℝ)
  have ha_ne : ∀ m : ℕ, a m ≠ 0 := by
    intro m h0
    have h0' : altEvenSum (2 * (4 * s * m + r)) (4 * s * m + r) (4 * s * m + r) = 0 :=
      Int.cast_eq_zero.mp h0
    have hm2 := (altEvenSum_diag_eq_zero_iff (4 * s * m + r)).mp h0'
    have hmod : (4 * s * m + r) % 4 = r % 4 := by
      rw [mul_assoc, Nat.mul_add_mod]
    rw [hmod] at hm2
    exact hr hm2
  have ha_ne_q : ∀ m : ℕ, (altEvenSum (2 * (4 * s * m + r)) (4 * s * m + r) (4 * s * m + r) : ℚ) ≠ 0 := by
    intro m h0
    apply ha_ne m
    dsimp [a]
    have h0' : altEvenSum (2 * (4 * s * m + r)) (4 * s * m + r) (4 * s * m + r) = 0 :=
      Int.cast_eq_zero.mp h0
    simp [h0']
  have hP0_ne : P0 ≠ 0 := by
    intro hP0
    have hQ0 : Q0 = 0 := by
      apply poly_eq_zero_of_infinite_nat_roots Q0
      intro N
      refine ⟨max N M, le_max_left N M, ?_⟩
      have h := hrec (max N M) (le_max_right N M)
      rw [hP0, eval_zero, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (ha_ne_q (max N M))
    rcases hPQ with hP | hQ
    · exact hP hP0
    · exact hQ hQ0
  have hQ0_ne : Q0 ≠ 0 := by
    intro hQ0
    have hP0 : P0 = 0 := by
      apply poly_eq_zero_of_infinite_nat_roots P0
      intro N
      refine ⟨max N M, le_max_left N M, ?_⟩
      have h := hrec (max N M) (le_max_right N M)
      rw [hQ0, eval_zero, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (ha_ne_q (max N M + 1))
    exact hP0_ne hP0
  have hrecR : ∀ m ≥ M,
      ((P0.eval (m : ℚ) : ℚ) : ℝ) * a (m + 1) = ((Q0.eval (m : ℚ) : ℚ) : ℝ) * a m := by
    intro m hm
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hrec m hm)
    simpa [a] using h
  have hlim : Tendsto (fun m : ℕ => a (m + 1) / a m) atTop
      (nhds ((-1 : ℝ) ^ s * (2 + Real.sqrt 2) ^ (4 * s))) := by
    have hEq : (fun m : ℕ => a (m + 1) / a m) =
        fun m : ℕ => (-1 : ℝ) ^ s * (T (4 * s * m + r + 4 * s) / T (4 * s * m + r)) := by
      ext m
      have hidx : 4 * s * (m + 1) + r = (4 * s * m + r) + 4 * s := by ring
      dsimp [a]
      rw [hidx]
      have hmod : (4 * s * m + r) % 4 ≠ 2 := by
        rw [mul_assoc, Nat.mul_add_mod]
        exact hr
      exact altEvenSum_diag_step_four (4 * s * m + r) s hmod
    rw [hEq]
    exact (T_step_ratio_tendsto (4 * s) r (by omega)).const_mul ((-1 : ℝ) ^ s)
  exact rat_poly_rec_irrational_absurd P0 Q0 hP0_ne hQ0_ne a M
    ((-1 : ℝ) ^ s * (2 + Real.sqrt 2) ^ (4 * s))
    (irrational_signed_two_add_sqrt_two_pow_four_mul s hs) ha_ne hrecR hlim

lemma mul_add_mod_four (d m r : ℕ) : (d * m + r) % 4 = ((d % 4) * (m % 4) + r % 4) % 4 := by
  have hd : d = 4 * (d / 4) + d % 4 := (Nat.div_add_mod d 4).symm
  have hm : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have hr : r = 4 * (r / 4) + r % 4 := (Nat.div_add_mod r 4).symm
  have h : d * m + r =
      4 * (4 * (d / 4) * (m / 4) + (d / 4) * (m % 4) + (d % 4) * (m / 4) + r / 4) +
        ((d % 4) * (m % 4) + r % 4) := by
    conv_lhs => rw [hd, hm, hr]
    ring
  rw [h, Nat.mul_add_mod]

lemma no_hypergeometric :
    ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ,
      (∃ m : ℕ, altEvenCoeff (2 * (d * m + r)) (d * m + r) (d * m + r) ≠ 0) →
      ¬ IsHypergeometric (fun m =>
          altEvenCoeff (2 * (d * m + r)) (d * m + r) (d * m + r)) := by
  intro d hd r ⟨m0, hm0⟩ ⟨P, Q, M, hPQ, hrec⟩
  let f : ℕ → ℤ := fun m => altEvenSum (2 * (d * m + r)) (d * m + r) (d * m + r)
  have hrec' : ∀ m ≥ M, P.eval (m : ℂ) * (f (m + 1) : ℂ) = Q.eval (m : ℂ) * (f m : ℂ) := by
    intro m hm
    have h := hrec m hm
    dsimp only at h
    rw [altEvenCoeff_eq_altEvenSum, altEvenCoeff_eq_altEvenSum] at h
    exact h
  obtain ⟨P0, Q0, hPQ0, hrecQ⟩ := descent_to_rat f P Q M hPQ hrec'
  have hm0_mod : (d * m0 + r) % 4 ≠ 2 := by
    intro h2
    apply hm0
    rw [altEvenCoeff_eq_altEvenSum]
    have hz : altEvenSum (2 * (d * m0 + r)) (d * m0 + r) (d * m0 + r) = 0 :=
      (altEvenSum_diag_eq_zero_iff (d * m0 + r)).mpr h2
    simp [hz]
  have hkill_zeros :
      (∀ N : ℕ, ∃ m ≥ N, (d * m + r) % 4 = 2 ∧ (d * (m + 1) + r) % 4 ≠ 2) →
      (∀ N : ℕ, ∃ m ≥ N, (d * m + r) % 4 ≠ 2) → False := by
    intro hz hnz
    have hP0 : P0 = 0 := by
      apply poly_eq_zero_of_infinite_nat_roots P0
      intro N
      obtain ⟨m, hm, hm2, hm1⟩ := hz (max N M)
      refine ⟨m, le_trans (le_max_left N M) hm, ?_⟩
      have h := hrecQ m (le_trans (le_max_right N M) hm)
      have hfm : f m = 0 := (altEvenSum_diag_eq_zero_iff (d * m + r)).mpr hm2
      have hfm1 : (f (m + 1) : ℚ) ≠ 0 := by
        intro h0
        have h0' : f (m + 1) = 0 := Int.cast_eq_zero.mp h0
        exact hm1 ((altEvenSum_diag_eq_zero_iff (d * (m + 1) + r)).mp h0')
      rw [hfm, Int.cast_zero, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hfm1
    have hQ0 : Q0 = 0 := by
      apply poly_eq_zero_of_infinite_nat_roots Q0
      intro N
      obtain ⟨m, hm, hmn2⟩ := hnz (max N M)
      refine ⟨m, le_trans (le_max_left N M) hm, ?_⟩
      have h := hrecQ m (le_trans (le_max_right N M) hm)
      rw [hP0, eval_zero, zero_mul] at h
      have hfm : (f m : ℚ) ≠ 0 := by
        intro h0
        have h0' : f m = 0 := Int.cast_eq_zero.mp h0
        exact hmn2 ((altEvenSum_diag_eq_zero_iff (d * m + r)).mp h0')
      exact (mul_eq_zero.mp h.symm).resolve_right hfm
    rcases hPQ0 with hP | hQ
    · exact hP hP0
    · exact hQ hQ0
  have hd4 : d % 4 < 4 := Nat.mod_lt d (by omega)
  interval_cases hdm : d % 4
  · -- d % 4 = 0: write d = 4 * s with s >= 1
    have hr2 : r % 4 ≠ 2 := by
      intro hr
      apply hm0_mod
      rw [mul_add_mod_four, hdm]
      omega
    have hs : 1 ≤ d / 4 := by omega
    have hds : d = 4 * (d / 4) := by omega
    have hrec_s : ∀ m ≥ M,
        P0.eval (m : ℚ) * (altEvenSum (2 * (4 * (d / 4) * (m + 1) + r))
          (4 * (d / 4) * (m + 1) + r) (4 * (d / 4) * (m + 1) + r) : ℚ) =
        Q0.eval (m : ℚ) * (altEvenSum (2 * (4 * (d / 4) * m + r))
          (4 * (d / 4) * m + r) (4 * (d / 4) * m + r) : ℚ) := by
      intro m hm
      have h := hrecQ m hm
      dsimp [f] at h
      rwa [← hds]
    exact no_hypergeometric_step_four_mul (d / 4) r hs hr2 P0 Q0 M hPQ0 hrec_s
  · -- d % 4 = 1
    apply hkill_zeros
    · intro N
      refine ⟨4 * N + (6 - r % 4), by omega, ?_, ?_⟩
      · rw [mul_add_mod_four, hdm]
        omega
      · rw [mul_add_mod_four, hdm]
        omega
    · intro N
      refine ⟨4 * N + (7 - r % 4), by omega, ?_⟩
      rw [mul_add_mod_four, hdm]
      omega
  · -- d % 4 = 2
    by_cases hr_even : r % 2 = 0
    · -- r even: alternates between 0 and 2 mod 4
      apply hkill_zeros
      · intro N
        by_cases hr0 : r % 4 = 0
        · refine ⟨2 * N + 1, by omega, ?_, ?_⟩
          · rw [mul_add_mod_four, hdm]
            omega
          · rw [mul_add_mod_four, hdm]
            omega
        · refine ⟨2 * N, by omega, ?_, ?_⟩
          · rw [mul_add_mod_four, hdm]
            omega
          · rw [mul_add_mod_four, hdm]
            omega
      · intro N
        by_cases hr0 : r % 4 = 0
        · refine ⟨2 * N, by omega, ?_⟩
          rw [mul_add_mod_four, hdm]
          omega
        · refine ⟨2 * N + 1, by omega, ?_⟩
          rw [mul_add_mod_four, hdm]
          omega
    · -- r odd: never 2 mod 4, double the step to 2 * d = 4 * s
      have hfm_ne : ∀ m : ℕ, (f m : ℚ) ≠ 0 := by
        intro m h0
        have h0' : f m = 0 := Int.cast_eq_zero.mp h0
        have hm2 := (altEvenSum_diag_eq_zero_iff (d * m + r)).mp h0'
        rw [mul_add_mod_four, hdm] at hm2
        omega
      have hP0_ne : P0 ≠ 0 := by
        intro hP0
        have hQ0 : Q0 = 0 := by
          apply poly_eq_zero_of_infinite_nat_roots Q0
          intro N
          refine ⟨max N M, le_max_left N M, ?_⟩
          have h := hrecQ (max N M) (le_max_right N M)
          rw [hP0, eval_zero, zero_mul] at h
          exact (mul_eq_zero.mp h.symm).resolve_right (hfm_ne (max N M))
        rcases hPQ0 with hP | hQ
        · exact hP hP0
        · exact hQ hQ0
      have hQ0_ne : Q0 ≠ 0 := by
        intro hQ0
        have hP0 : P0 = 0 := by
          apply poly_eq_zero_of_infinite_nat_roots P0
          intro N
          refine ⟨max N M, le_max_left N M, ?_⟩
          have h := hrecQ (max N M) (le_max_right N M)
          rw [hQ0, eval_zero, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_right (hfm_ne (max N M + 1))
        exact hP0_ne hP0
      let P1 : ℚ[X] := P0.comp (C 2 * X + C (0 : ℚ)) * P0.comp (C 2 * X + C (1 : ℚ))
      let Q1 : ℚ[X] := Q0.comp (C 2 * X + C (0 : ℚ)) * Q0.comp (C 2 * X + C (1 : ℚ))
      have hP1_ne : P1 ≠ 0 :=
        mul_ne_zero (comp_two_X_add_ne_zero P0 hP0_ne 0) (comp_two_X_add_ne_zero P0 hP0_ne 1)
      have hs : 1 ≤ (2 * d) / 4 := by omega
      have h2d : 2 * d = 4 * ((2 * d) / 4) := by omega
      have hr2 : r % 4 ≠ 2 := by omega
      have hrec2 : ∀ m ≥ M,
          P1.eval (m : ℚ) * (altEvenSum (2 * (4 * ((2 * d) / 4) * (m + 1) + r))
            (4 * ((2 * d) / 4) * (m + 1) + r) (4 * ((2 * d) / 4) * (m + 1) + r) : ℚ) =
          Q1.eval (m : ℚ) * (altEvenSum (2 * (4 * ((2 * d) / 4) * m + r))
            (4 * ((2 * d) / 4) * m + r) (4 * ((2 * d) / 4) * m + r) : ℚ) := by
        intro m hm
        have h1 := hrecQ (2 * m) (by omega)
        have h2 := hrecQ (2 * m + 1) (by omega)
        have hidx1 : 4 * ((2 * d) / 4) * (m + 1) + r = d * (2 * m + 1 + 1) + r := by
          rw [← h2d]
          ring
        have hidx0 : 4 * ((2 * d) / 4) * m + r = d * (2 * m) + r := by
          rw [← h2d]
          ring
        rw [hidx1, hidx0]
        have hP1_ev : P1.eval (m : ℚ) = P0.eval ((2 * m : ℕ) : ℚ) * P0.eval ((2 * m + 1 : ℕ) : ℚ) := by
          simp only [P1, eval_mul, eval_comp, eval_add, eval_C, eval_X, add_zero]
          push_cast
          rfl
        have hQ1_ev : Q1.eval (m : ℚ) = Q0.eval ((2 * m : ℕ) : ℚ) * Q0.eval ((2 * m + 1 : ℕ) : ℚ) := by
          simp only [Q1, eval_mul, eval_comp, eval_add, eval_C, eval_X, add_zero]
          push_cast
          rfl
        rw [hP1_ev, hQ1_ev]
        change P0.eval ((2 * m : ℕ) : ℚ) * P0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m + 1 + 1) : ℚ) =
          Q0.eval ((2 * m : ℕ) : ℚ) * Q0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m) : ℚ)
        calc P0.eval ((2 * m : ℕ) : ℚ) * P0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m + 1 + 1) : ℚ)
            = P0.eval ((2 * m : ℕ) : ℚ) * (P0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m + 1 + 1) : ℚ)) := by ring
          _ = P0.eval ((2 * m : ℕ) : ℚ) * (Q0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m + 1) : ℚ)) := by rw [h2]
          _ = Q0.eval ((2 * m + 1 : ℕ) : ℚ) * (P0.eval ((2 * m : ℕ) : ℚ) * (f (2 * m + 1) : ℚ)) := by ring
          _ = Q0.eval ((2 * m + 1 : ℕ) : ℚ) * (Q0.eval ((2 * m : ℕ) : ℚ) * (f (2 * m) : ℚ)) := by rw [h1]
          _ = Q0.eval ((2 * m : ℕ) : ℚ) * Q0.eval ((2 * m + 1 : ℕ) : ℚ) * (f (2 * m) : ℚ) := by ring
      exact no_hypergeometric_step_four_mul ((2 * d) / 4) r hs hr2 P1 Q1 M (Or.inl hP1_ne) hrec2
  · -- d % 4 = 3
    apply hkill_zeros
    · intro N
      refine ⟨4 * N + (r % 4 + 2), by omega, ?_, ?_⟩
      · rw [mul_add_mod_four, hdm]
        omega
      · rw [mul_add_mod_four, hdm]
        omega
    · intro N
      refine ⟨4 * N + (r % 4 + 3), by omega, ?_⟩
      rw [mul_add_mod_four, hdm]
      omega

end OMA.P_mo_213076_c3

theorem OMA.solution : type_of% @OMA.S_mo_213076_c3.main :=
  ⟨fun n k l _ => OMA.P_mo_213076_c3.altEvenCoeff_eq_altEvenSum n k l,
   OMA.P_mo_213076_c3.no_bare_choose,
   OMA.P_mo_213076_c3.no_gen_choose,
   OMA.P_mo_213076_c3.no_hypergeometric⟩

