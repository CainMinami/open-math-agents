import OMAStatements.S_oeis_a267484_c2

namespace OMA_oeis_a267484_c2_proof

open Polynomial
open OMA.S_oeis_a267484_c2

private abbrev LP := LaurentPolynomial ℚ
private noncomputable abbrev qPow (k : ℤ) : LP := LaurentPolynomial.T k

private lemma coeff_mul_qPow (p : LP) (k j : ℤ) :
    (p * qPow k).coeff j = p.coeff (j - k) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul]; change (p * qPow k).coeff j + (q * qPow k).coeff j = p.coeff (j - k) + q.coeff (j - k); rw [hp, hq]
  | C_mul_T n a =>
    rw [show LaurentPolynomial.C a * qPow n * qPow k = LaurentPolynomial.C a * qPow (n + k) by
      rw [mul_assoc, qPow, qPow, ← LaurentPolynomial.T_add]]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (n + k)).coeff j =
      (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff (j - k)
    rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change Finsupp.single (n + k) a j = Finsupp.single n a (j - k)
    simp only [Finsupp.single_apply]
    congr 1; exact propext (by omega)

private lemma coeff_one_lp (j : ℤ) : (1 : LP).coeff j = if j = 0 then 1 else 0 := by
  have : (1 : LP) = LaurentPolynomial.C 1 := by simp
  rw [this, LaurentPolynomial.C_apply]

private lemma gauss_gt_zero (M m : ℕ) (h : M < m) : gauss M m = 0 := by
  induction M generalizing m with
  | zero => cases m with | zero => omega | succ m => simp [gauss]
  | succ M ih =>
    cases m with
    | zero => omega
    | succ m => simp [gauss, ih m (by omega), ih (m + 1) (by omega)]

private lemma gauss_natDegree_le (M m : ℕ) :
    ((gauss M m).map (Int.castRingHom ℚ)).natDegree ≤ m * (M - m) := by
  induction M generalizing m with
  | zero => cases m <;> simp [gauss]
  | succ M ih =>
    cases m with
    | zero => simp [gauss]
    | succ m =>
      rw [gauss, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · calc ((gauss M m).map (Int.castRingHom ℚ)).natDegree
            ≤ m * (M - m) := ih m
          _ ≤ (m + 1) * (M + 1 - (m + 1)) := by
              rw [show M + 1 - (m + 1) = M - m by omega]
              exact Nat.mul_le_mul_right _ (Nat.le_succ m)
      · by_cases hm : m + 1 ≤ M
        · calc (X ^ (m + 1) * (gauss M (m + 1)).map (Int.castRingHom ℚ)).natDegree
              ≤ (X ^ (m + 1) : ℚ[X]).natDegree +
                  ((gauss M (m + 1)).map (Int.castRingHom ℚ)).natDegree :=
                  Polynomial.natDegree_mul_le
            _ ≤ (m + 1) + (m + 1) * (M - (m + 1)) := by
                  rw [Polynomial.natDegree_X_pow]; exact Nat.add_le_add_left (ih (m + 1)) _
            _ = (m + 1) * (M + 1 - (m + 1)) := by
                  rw [show M + 1 - (m + 1) = (M - (m + 1)) + 1 by omega]; ring
        · simp [gauss_gt_zero M (m + 1) (by omega)]

private lemma rowPoly_eq_coeff (m n : ℕ) : rowPoly m n = (bigG m n).coeff m := by
  unfold rowPoly
  have h1 : (derivative^[m] (bigG m n)).eval 0 = (derivative^[m] (bigG m n)).coeff 0 :=
    (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [h1, Polynomial.coeff_iterate_derivative, zero_add]
  simp only [Nat.descFactorial_self, nsmul_eq_mul, ← mul_assoc]
  have hne : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hcast : (m.factorial : ℚ[X]) = Polynomial.C (m.factorial : ℚ) := by simp
  rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

private lemma tri_succ (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  cases k with
  | zero => simp
  | succ k =>
    have : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, this, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma q_binom_ok (M : ℕ) :
    ∏ j ∈ Finset.range M, ((1 : Polynomial LP) + X * C (qPow (j : ℤ))) =
      ∑ r ∈ Finset.range (M + 1),
        X ^ r * C (qPow ((r * (r - 1) / 2 : ℕ) : ℤ) *
          Polynomial.toLaurent ((gauss M r).map (Int.castRingHom ℚ))) := by
  induction M with
  | zero => simp [gauss]
  | succ M ih =>
    let G (r : ℕ) : LP := Polynomial.toLaurent ((gauss M r).map (Int.castRingHom ℚ))
    let F (r : ℕ) : Polynomial LP := X ^ r * C (qPow ((r * (r - 1) / 2 + r : ℕ) : ℤ) * G r)
    have hprod :
        ∏ j ∈ Finset.range (M + 1), ((1 : Polynomial LP) + X * C (qPow (j : ℤ))) =
          ((1 : Polynomial LP) + X) *
            ∏ j ∈ Finset.range M, ((1 : Polynomial LP) + (X * C (qPow 1)) * C (qPow (j : ℤ))) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, qPow, LaurentPolynomial.T_zero, map_one, mul_one]
      rw [mul_comm]
      refine congrArg (((1 : Polynomial LP) + X) * ·) (Finset.prod_congr rfl fun j _ => ?_)
      rw [mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
      congr 3; push_cast; ring
    have hev :
        ∏ j ∈ Finset.range M, ((1 : Polynomial LP) + (X * C (qPow 1)) * C (qPow (j : ℤ))) =
          ∑ r ∈ Finset.range (M + 1), F r := by
      let ev : Polynomial LP →+* Polynomial LP :=
        Polynomial.eval₂RingHom Polynomial.C (X * C (qPow 1))
      have h := congrArg ev ih
      simp only [map_prod, map_add, map_one, map_mul, map_pow, map_sum] at h
      have hevX : ev X = X * C (qPow 1) := by simp [ev, Polynomial.coe_eval₂RingHom]
      have hevC : ∀ a : LP, ev (C a) = C a := fun a => by simp [ev, Polynomial.coe_eval₂RingHom]
      simp only [hevX, hevC] at h
      rw [h]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [F, G]
      rw [mul_pow, ← map_pow, mul_assoc, ← map_mul]
      congr 2
      have hp : (qPow 1) ^ r = qPow (r : ℤ) := by
        simp [qPow, LaurentPolynomial.T_pow]
      rw [hp, ← map_mul, ← mul_assoc]
      congr 1
      simp only [qPow, ← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    trans ((1 : Polynomial LP) + X) * ∑ r ∈ Finset.range (M + 1), F r
    · rw [hprod, hev]
    rw [add_mul, one_mul, Finset.mul_sum]
    have hsplitL : ∑ r ∈ Finset.range (M + 1), F r =
        1 + ∑ k ∈ Finset.range M, F (k + 1) := by
      rw [Finset.sum_range_succ']
      have hF0 : F 0 = 1 := by simp [F, G, gauss]
      rw [hF0, add_comm]
    have hpad : ∑ k ∈ Finset.range M, F (k + 1) = ∑ k ∈ Finset.range (M + 1), F (k + 1) := by
      rw [Finset.sum_range_succ]
      have hz : F (M + 1) = 0 := by simp [F, G, gauss_gt_zero M (M + 1) (Nat.lt_succ_self M)]
      rw [hz, add_zero]
    rw [hsplitL, hpad, add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun r => X ^ r * C (qPow ((r * (r - 1) / 2 : ℕ) : ℤ) *
      Polynomial.toLaurent ((gauss (M + 1) r).map (Int.castRingHom ℚ))))]
    rw [add_comm (1 : Polynomial LP)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      change X ^ (k + 1) * C (qPow (((k + 1) * k / 2 + (k + 1) : ℕ) : ℤ) * G (k + 1)) +
          X * (X ^ k * C (qPow ((k * (k - 1) / 2 + k : ℕ) : ℤ) * G k)) =
        X ^ (k + 1) * C (qPow (((k + 1) * k / 2 : ℕ) : ℤ) *
          Polynomial.toLaurent ((gauss (M + 1) (k + 1)).map (Int.castRingHom ℚ)))
      have hterm1 : X * (X ^ k * C (qPow ((k * (k - 1) / 2 + k : ℕ) : ℤ) * G k)) =
          X ^ (k + 1) * C (qPow (((k + 1) * k / 2 : ℕ) : ℤ) * G k) := by
        rw [← mul_assoc, ← pow_succ', tri_succ k]
      have hterm2 : qPow (((k + 1) * k / 2 + (k + 1) : ℕ) : ℤ) =
          qPow (((k + 1) * k / 2 : ℕ) : ℤ) * qPow ((k + 1 : ℕ) : ℤ) := by
        simp only [qPow, ← LaurentPolynomial.T_add, Nat.cast_add]
      rw [hterm1, ← mul_add, ← map_add, hterm2, mul_assoc, ← mul_add]
      congr 2
      simp only [G, gauss, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, map_add, map_mul, Polynomial.toLaurent_X_pow, qPow]
      ring
    · simp [qPow, gauss]

private noncomputable def evalLP : ℚ[X] →ₐ[ℚ] LP :=
  Polynomial.aeval (qPow 1 + qPow (-1))

private lemma chebHalf_evalLP (k : ℕ) :
    evalLP (chebHalf k) = LaurentPolynomial.C (1 / 2 : ℚ) * (qPow (k : ℤ) + qPow (-(k : ℤ))) := by
  have hrec : ∀ n : ℕ,
      evalLP (chebHalf n) = LaurentPolynomial.C (1 / 2 : ℚ) * (qPow (n : ℤ) + qPow (-(n : ℤ))) ∧
      evalLP (chebHalf (n + 1)) =
        LaurentPolynomial.C (1 / 2 : ℚ) * (qPow ((n + 1 : ℕ) : ℤ) + qPow (-((n + 1 : ℕ) : ℤ))) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [chebHalf, evalLP, qPow, Nat.cast_zero, neg_zero, Chebyshev.T_zero,
          Polynomial.one_comp, map_one, LaurentPolynomial.T_zero]
        rw [show (1 : LP) + 1 = LaurentPolynomial.C 2 by rw [← map_one LaurentPolynomial.C, ← map_add]; norm_num, ← map_mul]
        norm_num
      · simp only [chebHalf, evalLP, qPow, zero_add, Nat.cast_one, Chebyshev.T_one,
          Polynomial.X_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        simp only [← LaurentPolynomial.C_eq_algebraMap]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hch : chebHalf (n + 2) = X * chebHalf (n + 1) - chebHalf n := by
        simp only [chebHalf, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
          Chebyshev.T_add_two ℚ (n : ℤ), Polynomial.sub_comp, Polynomial.mul_comp,
          Polynomial.ofNat_comp, Polynomial.X_comp,
          show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
        have h2h : (2 : ℚ[X]) * (C (1 / 2 : ℚ) * X) = X := by
          rw [← mul_assoc, show (2 : ℚ[X]) = C 2 by simp [Polynomial.C_ofNat], ← map_mul]; norm_num
        rw [show (↑(2 : ℕ) : ℚ[X]) = 2 by norm_num, h2h]
      rw [hch, map_sub, map_mul, ih.2, ih.1]
      have hx : evalLP X = qPow 1 + qPow (-1) := Polynomial.aeval_X _
      rw [hx]
      have hprod :
          (qPow 1 + qPow (-1)) * (qPow ((n + 1 : ℕ) : ℤ) + qPow (-((n + 1 : ℕ) : ℤ))) =
            (qPow ((n + 2 : ℕ) : ℤ) + qPow (-((n + 2 : ℕ) : ℤ))) +
            (qPow (n : ℤ) + qPow (-(n : ℤ))) := by
        simp only [add_mul, mul_add, qPow, ← LaurentPolynomial.T_add]
        have e1 : (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) := by omega
        have e2 : (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
        have e3 : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
        have e4 : (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) := by omega
        rw [e1, e2, e3, e4]; ring
      rw [show (qPow 1 + qPow (-1)) *
            (LaurentPolynomial.C (1 / 2 : ℚ) *
              (qPow ((n + 1 : ℕ) : ℤ) + qPow (-((n + 1 : ℕ) : ℤ)))) =
          LaurentPolynomial.C (1 / 2 : ℚ) *
            ((qPow 1 + qPow (-1)) *
              (qPow ((n + 1 : ℕ) : ℤ) + qPow (-((n + 1 : ℕ) : ℤ)))) by ring,
        hprod]
      ring
  exact (hrec k).1

private lemma g_eq (m n : ℕ) :
    let N := n + (m - m % 2) / 2
    g m n = N * m - m * (m - 1) / 2 ∧
    m * (m - 1) / 2 ≤ N * m ∧
    m * (2 * N + 1 - m) = 2 * g m n ∧
    2 * N + 1 = 2 * n + m + 1 - m % 2 := by
  intro N
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · have hmod : 2 * a % 2 = 0 := by omega
    have hN : N = n + a := by simp only [N, hmod]; omega
    have hg : g (2 * a) n = (2 * n + 1) * a := by
      simp only [g, hmod, show ¬(0 = 1) by norm_num, if_false]
      have : (2 * n + 1) * (2 * a) = 2 * ((2 * n + 1) * a) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have htri : 2 * a * (2 * a - 1) / 2 = a * (2 * a - 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have hle : a * (2 * a - 1) ≤ (n + a) * (2 * a) := by
      cases a with
      | zero => simp
      | succ a =>
        have : (n + (a + 1)) * (2 * (a + 1)) = (a + 1) * (2 * (a + 1) - 1) + (2 * n + 1) * (a + 1) := by
          rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega]; ring
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg, hN, htri]
      cases a with
      | zero => simp
      | succ a =>
        have : (n + (a + 1)) * (2 * (a + 1)) = (a + 1) * (2 * (a + 1) - 1) + (2 * n + 1) * (a + 1) := by
          rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega]; ring
        omega
    · rw [hN, htri]; exact hle
    · rw [hg, hN]
      have : 2 * (n + a) + 1 - 2 * a = 2 * n + 1 := by omega
      rw [this]; ring
    · rw [hN, hmod]; omega
  · have hmod : (2 * a + 1) % 2 = 1 := by omega
    have hN : N = n + a := by simp only [N, hmod]; omega
    have hg : g (2 * a + 1) n = (2 * a + 1) * n := by simp [g, hmod]
    have htri : (2 * a + 1) * (2 * a) / 2 = (2 * a + 1) * a := by
      have : (2 * a + 1) * (2 * a) = 2 * ((2 * a + 1) * a) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hprod : (n + a) * (2 * a + 1) = (2 * a + 1) * a + (2 * a + 1) * n := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg, hN, Nat.add_sub_cancel, htri, hprod]; omega
    · rw [hN, Nat.add_sub_cancel, htri, hprod]; omega
    · rw [hg, hN]
      have : 2 * (n + a) + 1 - (2 * a + 1) = 2 * n := by omega
      rw [this]; ring
    · rw [hN, hmod]; omega

private lemma evalLP_coeff_natDegree (p : ℚ[X]) :
    (evalLP p).coeff (p.natDegree : ℤ) = p.coeff p.natDegree := by
  have hpow : ∀ k : ℕ,
      ((qPow 1 + qPow (-1)) ^ k).coeff (k : ℤ) = 1 ∧
      ∀ j : ℤ, (k : ℤ) < j → ((qPow 1 + qPow (-1)) ^ k).coeff j = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, coeff_one_lp, if_pos (by simp)], fun j hj => ?_⟩
      rw [pow_zero, coeff_one_lp, if_neg (by omega)]
    | succ k ih =>
      rw [pow_succ, mul_add]
      constructor
      · change ((qPow 1 + qPow (-1)) ^ k * qPow 1).coeff ((k + 1 : ℕ) : ℤ) +
            ((qPow 1 + qPow (-1)) ^ k * qPow (-1)).coeff ((k + 1 : ℕ) : ℤ) = 1
        rw [coeff_mul_qPow, coeff_mul_qPow,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, ih.1,
          ih.2 (((k + 1 : ℕ) : ℤ) - (-1)) (by omega), add_zero]
      · intro j hj
        change ((qPow 1 + qPow (-1)) ^ k * qPow 1).coeff j +
            ((qPow 1 + qPow (-1)) ^ k * qPow (-1)).coeff j = 0
        rw [coeff_mul_qPow, coeff_mul_qPow,
          ih.2 (j - 1) (by omega), ih.2 (j - (-1)) (by omega), add_zero]
  have hsum : evalLP p = ∑ k ∈ Finset.range (p.natDegree + 1),
      LaurentPolynomial.C (p.coeff k) * (qPow 1 + qPow (-1)) ^ k := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [evalLP, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← LaurentPolynomial.C_eq_algebraMap]
  rw [hsum, Finset.sum_range_succ]
  change (∑ k ∈ Finset.range p.natDegree, LaurentPolynomial.C (p.coeff k) * (qPow 1 + qPow (-1)) ^ k).coeff (p.natDegree : ℤ) +
      (LaurentPolynomial.C (p.coeff p.natDegree) * (qPow 1 + qPow (-1)) ^ p.natDegree).coeff (p.natDegree : ℤ) = _
  have hcoeff_smul : ∀ (a : ℚ) (f : LP) (j : ℤ), (LaurentPolynomial.C a * f).coeff j = a * f.coeff j := by
    intro a f j
    rw [← LaurentPolynomial.smul_eq_C_mul]
    rfl
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → LP) (j : ℤ),
      (∑ k ∈ s, f k).coeff j = ∑ k ∈ s, (f k).coeff j := by
    intro s f j
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (f a).coeff j + (∑ k ∈ s, f k).coeff j = _
      rw [ih]
  have hlow : (∑ k ∈ Finset.range p.natDegree,
      LaurentPolynomial.C (p.coeff k) * (qPow 1 + qPow (-1)) ^ k).coeff (p.natDegree : ℤ) = 0 := by
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : (k : ℤ) < (p.natDegree : ℤ) := by exact_mod_cast Finset.mem_range.mp hk
    rw [hcoeff_smul, (hpow k).2 _ hklt, mul_zero]
  rw [hlow, zero_add, hcoeff_smul, (hpow p.natDegree).1, mul_one]

private lemma main_identity (m n : ℕ) :
    qPow (g m n : ℤ) * evalLP (rowPoly m n) =
      Polynomial.toLaurent ((gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)) := by
  set N := n + (m - m % 2) / 2
  have hgm := g_eq m n
  have hmap_bigG :
      (bigG m n).map evalLP.toRingHom =
        ∏ j ∈ Finset.range (2 * N + 1),
          ((1 : Polynomial LP) + (X * C (qPow (-(N : ℤ)))) * C (qPow (j : ℤ))) := by
    unfold bigG
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_C]
    have hfac : ∀ k ∈ Finset.Icc 1 N,
        (1 : Polynomial LP) + X ^ 2 + 2 * X * C (evalLP (chebHalf k)) =
          ((1 : Polynomial LP) + X * C (qPow (k : ℤ))) *
          ((1 : Polynomial LP) + X * C (qPow (-(k : ℤ)))) := by
      intro k _
      rw [chebHalf_evalLP]
      have hT1 : qPow (k : ℤ) * qPow (-(k : ℤ)) = 1 := by
        rw [qPow, qPow, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      have h2 : (2 : Polynomial LP) * C (LaurentPolynomial.C (1 / 2 : ℚ)) = 1 := by
        have hC2 : (2 : Polynomial LP) = C (LaurentPolynomial.C 2) := by
          rw [show (2 : Polynomial LP) = 1 + 1 by norm_num, show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_add, map_one, map_one]
        rw [hC2, ← map_mul, ← map_mul]
        norm_num
      calc (1 : Polynomial LP) + X ^ 2 +
              2 * X * C (LaurentPolynomial.C (1 / 2 : ℚ) * (qPow (k : ℤ) + qPow (-(k : ℤ))))
          = 1 + X ^ 2 +
              (2 * C (LaurentPolynomial.C (1 / 2 : ℚ))) * X * C (qPow (k : ℤ) + qPow (-(k : ℤ))) := by
              rw [map_mul]; ring
        _ = 1 + X ^ 2 + X * (C (qPow (k : ℤ)) + C (qPow (-(k : ℤ)))) := by
              rw [h2, one_mul, map_add]
        _ = 1 + X * C (qPow (k : ℤ)) + X * C (qPow (-(k : ℤ))) +
              X ^ 2 * C (qPow (k : ℤ) * qPow (-(k : ℤ))) := by
              rw [hT1, map_one, mul_one]; ring
        _ = (1 + X * C (qPow (k : ℤ))) * (1 + X * C (qPow (-(k : ℤ)))) := by
              rw [map_mul]; ring
    change (1 + X) * ∏ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (evalLP (chebHalf k))) = _
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    have hIcc :
        (1 + X) *
          ((∏ k ∈ Finset.Icc 1 N, ((1 : Polynomial LP) + X * C (qPow (k : ℤ)))) *
           (∏ k ∈ Finset.Icc 1 N, ((1 : Polynomial LP) + X * C (qPow (-(k : ℤ)))))) =
        ∏ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 : Polynomial LP) + X * C (qPow j)) := by
      have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
          insert 0 ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
                    (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨hlo, hhi⟩
          rcases lt_trichotomy j 0 with hlt | rfl | hgt
          · right; right; exact ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; exact ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hsplit, Finset.prod_insert (by simp)]
      rw [Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_image, Finset.mem_Icc] at hj1 hj2
        rcases hj1 with ⟨k1, ⟨h1, _⟩, rfl⟩
        rcases hj2 with ⟨k2, ⟨h2, _⟩, he⟩
        omega)]
      rw [Finset.prod_image (fun a _ b _ h => by exact_mod_cast h),
          Finset.prod_image (fun a _ b _ h => by omega)]
      simp [qPow, LaurentPolynomial.T_zero]
    rw [hIcc]
    refine Finset.prod_bij (fun j _ => (j + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ he; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr; simp only [Finset.mem_range] at hr
      exact ⟨(r : ℤ) - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [mul_assoc, ← map_mul]
      congr 3
      simp only [qPow, ← LaurentPolynomial.T_add]
      congr 1; omega
  have hq := q_binom_ok (2 * N + 1)
  let ev : Polynomial LP →+* Polynomial LP :=
    Polynomial.eval₂RingHom Polynomial.C (X * C (qPow (-(N : ℤ))))
  have hev := congrArg ev hq
  simp only [map_prod, map_add, map_one, map_mul, map_pow, map_sum] at hev
  have hevX : ev X = X * C (qPow (-(N : ℤ))) := by simp [ev, Polynomial.coe_eval₂RingHom]
  have hevC : ∀ a : LP, ev (C a) = C a := fun a => by simp [ev, Polynomial.coe_eval₂RingHom]
  simp only [hevX, hevC] at hev
  rw [← hmap_bigG] at hev
  have hcm := congrArg (fun P : Polynomial LP => P.coeff m) hev
  rw [Polynomial.coeff_map] at hcm
  rw [rowPoly_eq_coeff]
  change evalLP ((bigG m n).coeff m) = _ at hcm
  rw [hcm, Polynomial.finsetSum_coeff]
  have hsingle :
      ∑ r ∈ Finset.range (2 * N + 1 + 1),
        ((X * C (qPow (-(N : ℤ)))) ^ r *
          C (qPow ((r * (r - 1) / 2 : ℕ) : ℤ) *
            Polynomial.toLaurent ((gauss (2 * N + 1) r).map (Int.castRingHom ℚ)))).coeff m =
      qPow ((m * (m - 1) / 2 : ℕ) : ℤ) * qPow (-((N * m : ℕ) : ℤ)) *
        Polynomial.toLaurent ((gauss (2 * N + 1) m).map (Int.castRingHom ℚ)) := by
    have hm_le : m ∈ Finset.range (2 * N + 1 + 1) := by
      simp only [Finset.mem_range]; omega
    rw [Finset.sum_eq_single m]
    · rw [mul_pow, ← map_pow, mul_assoc, ← map_mul, Polynomial.coeff_X_pow_mul']
      simp only [le_refl, ite_true, tsub_self, Polynomial.coeff_C_zero]
      rw [show (qPow (-(N : ℤ))) ^ m = qPow (-((N * m : ℕ) : ℤ)) by
        simp only [qPow, LaurentPolynomial.T_pow]; congr 1; push_cast; ring, ← mul_assoc, mul_comm (qPow (-((N * m : ℕ) : ℤ)))]
    · intro r _ hrm
      rw [mul_pow, ← map_pow, mul_assoc, ← map_mul, Polynomial.coeff_X_pow_mul']
      by_cases hle : r ≤ m
      · rw [if_pos hle, Polynomial.coeff_C_of_ne_zero (by omega)]
      · rw [if_neg hle]
    · intro h; exact (h hm_le).elim
  simp only [← map_mul]
  rw [hsingle, ← mul_assoc, ← mul_assoc, hgm.2.2.2]
  have hexp : (g m n : ℤ) + (((m * (m - 1) / 2 : ℕ) : ℤ) + -((N * m : ℕ) : ℤ)) = 0 := by
    have ha : g m n = N * m - m * (m - 1) / 2 := hgm.1
    have hb : m * (m - 1) / 2 ≤ N * m := hgm.2.1
    omega
  have h1 : qPow (g m n : ℤ) * qPow ((m * (m - 1) / 2 : ℕ) : ℤ) * qPow (-((N * m : ℕ) : ℤ)) = 1 := by
    rw [mul_assoc]
    simp only [qPow, ← LaurentPolynomial.T_add]
    rw [hexp, LaurentPolynomial.T_zero]
  rw [h1, one_mul]

private lemma rowPoly_natDegree_le (m n : ℕ) : (rowPoly m n).natDegree ≤ g m n := by
  by_contra hgt
  push Not at hgt
  have hne : rowPoly m n ≠ 0 := by intro h; simp [h] at hgt
  set d := (rowPoly m n).natDegree
  have hcoeff_ne : (rowPoly m n).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hid := congrArg (fun p : LP => p.coeff ((g m n + d : ℕ) : ℤ)) (main_identity m n)
  have hlhs : (qPow (g m n : ℤ) * evalLP (rowPoly m n)).coeff ((g m n + d : ℕ) : ℤ) =
      (rowPoly m n).coeff d := by
    rw [mul_comm, coeff_mul_qPow, show ((g m n + d : ℕ) : ℤ) - (g m n : ℤ) = (d : ℤ) by omega]
    exact evalLP_coeff_natDegree (rowPoly m n)
  have hdeg_g : ((gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)).natDegree ≤ 2 * g m n := by
    have hgm := g_eq m n
    calc ((gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)).natDegree
        ≤ m * ((2 * n + m + 1 - m % 2) - m) := gauss_natDegree_le _ _
      _ = 2 * g m n := by rw [← hgm.2.2.2]; exact hgm.2.2.1
  have hrhs : (Polynomial.toLaurent ((gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ))).coeff
      ((g m n + d : ℕ) : ℤ) = 0 := by
    rw [LaurentPolynomial.coeff_toLaurent]
    change (Finsupp.mapDomain (⇑Nat.castEmbedding) _) (Nat.castEmbedding (g m n + d)) = 0
    rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    have hlt : ((gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ)).natDegree < g m n + d := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [hlhs, hrhs] at hid
  exact hcoeff_ne hid

private lemma general_identity (m n : ℕ) :
    ∑ k ∈ Finset.range (g m n + 1),
        C ((rowPoly m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) =
      (gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ) := by
  apply Polynomial.toLaurent_injective
  rw [← main_identity m n]
  have hsum : rowPoly m n = ∑ k ∈ Finset.range (g m n + 1),
      C ((rowPoly m n).coeff k) * X ^ k := by
    have hdeg := rowPoly_natDegree_le m n
    conv_lhs => rw [Polynomial.as_sum_range' (rowPoly m n) (g m n + 1) (by omega)]
    refine Finset.sum_congr rfl fun k _ => Polynomial.C_mul_X_pow_eq_monomial.symm
  conv_rhs => rw [hsum]
  simp only [evalLP, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ g m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : qPow (1 : ℤ) * (qPow 1 + qPow (-1)) = Polynomial.toLaurent (1 + X ^ 2 : ℚ[X]) := by
    simp only [qPow, mul_add, ← LaurentPolynomial.T_add, map_add, Polynomial.toLaurent_one,
      Polynomial.toLaurent_X_pow]
    norm_num; ring
  have hTk : qPow (g m n : ℤ) * (qPow 1 + qPow (-1)) ^ k =
      Polynomial.toLaurent ((1 + X ^ 2 : ℚ[X]) ^ k * X ^ (g m n - k)) := by
    rw [map_mul, map_pow, ← h1, mul_pow, Polynomial.toLaurent_X_pow]
    rw [show (qPow 1) ^ k = qPow (k : ℤ) by simp [qPow, LaurentPolynomial.T_pow]]
    rw [mul_right_comm (qPow (k : ℤ)), show qPow (k : ℤ) * qPow ((g m n - k : ℕ) : ℤ) = qPow (g m n : ℤ) by
        simp only [qPow, ← LaurentPolynomial.T_add]; congr 1; omega]
  simp only [← LaurentPolynomial.C_eq_algebraMap]
  rw [show qPow (g m n : ℤ) * (LaurentPolynomial.C ((rowPoly m n).coeff k) * (qPow 1 + qPow (-1)) ^ k) =
      LaurentPolynomial.C ((rowPoly m n).coeff k) * (qPow (g m n : ℤ) * (qPow 1 + qPow (-1)) ^ k) by ring,
    hTk]
  simp only [map_mul, map_pow, Polynomial.toLaurent_C, mul_assoc]

private lemma rowPoly_4_0 : rowPoly 4 0 = -1 + X + X ^ 2 := by
  rw [rowPoly_eq_coeff]
  have hN : 0 + (4 - 4 % 2) / 2 = 2 := by norm_num
  have hT1 : chebHalf 1 = C (1 / 2 : ℚ) * X := by
    simp [chebHalf, Chebyshev.T_one]
  have hT2 : chebHalf 2 = C (1 / 2 : ℚ) * X ^ 2 - 1 := by
    simp only [chebHalf, Nat.cast_ofNat, Chebyshev.T_two, Polynomial.sub_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.ofNat_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    have h2 : (2 : ℚ[X]) * C (1 / 2 : ℚ) ^ 2 = C (1 / 2 : ℚ) := by
      have hC2 : (2 : ℚ[X]) = C 2 := by rw [show (2 : ℚ[X]) = 1 + 1 by norm_num, show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      rw [hC2, ← map_pow, ← map_mul]; norm_num
    calc (2 : ℚ[X]) * (C (1 / 2 : ℚ) * X) ^ 2 - 1
        = ((2 : ℚ[X]) * C (1 / 2 : ℚ) ^ 2) * X ^ 2 - 1 := by ring
      _ = C (1 / 2 : ℚ) * X ^ 2 - 1 := by rw [h2]
  unfold bigG
  rw [hN, show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide), hT1, hT2]
  have hp : (1 + X : Polynomial ℚ[X]) *
      ((1 + X ^ 2 + 2 * X * C (C (1 / 2 : ℚ) * X)) *
       (1 + X ^ 2 + 2 * X * C (C (1 / 2 : ℚ) * X ^ 2 - 1))) =
    C (-1 + X + X ^ 2) * X ^ 4 +
    C (X ^ 3 + X ^ 2 - X) * X ^ 3 +
    C (X ^ 3 + X ^ 2 - X) * X ^ 2 +
    C (X ^ 2 + X - 1) * X + 1 + X ^ 5 := by
    have h2h : (2 : Polynomial ℚ[X]) * C (C (1 / 2 : ℚ)) = 1 := by
      have hC2 : (2 : Polynomial ℚ[X]) = C (C 2) := by
        rw [show (2 : Polynomial ℚ[X]) = 1 + 1 by norm_num, show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_add, map_one, map_one]
      rw [hC2, ← map_mul, ← map_mul]; norm_num
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one]
    have h1 : 2 * X * (C (C (1 / 2 : ℚ)) * C X) = X * C X := by
      rw [show 2 * X * (C (C (1 / 2 : ℚ)) * C X) = (2 * C (C (1 / 2 : ℚ))) * X * C X by ring, h2h, one_mul]
    have h2 : 2 * X * (C (C (1 / 2 : ℚ)) * C X ^ 2 - 1) = X * (C X ^ 2 - 2) := by
      rw [show 2 * X * (C (C (1 / 2 : ℚ)) * C X ^ 2 - 1) =
        (2 * C (C (1 / 2 : ℚ))) * X * C X ^ 2 - 2 * X by ring, h2h, one_mul]; ring
    rw [h1, h2]
    ring
  rw [hp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  norm_num

end OMA_oeis_a267484_c2_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267484_c2.main :=
  ⟨fun n => by simpa [show 2 * n + 4 + 1 - 4 % 2 = 2 * n + 5 by omega] using
     OMA_oeis_a267484_c2_proof.general_identity 4 n,
   OMA_oeis_a267484_c2_proof.general_identity,
   OMA_oeis_a267484_c2_proof.rowPoly_natDegree_le,
   OMA_oeis_a267484_c2_proof.rowPoly_4_0⟩
