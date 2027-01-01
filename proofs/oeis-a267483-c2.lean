import OMAStatements.S_oeis_a267483_c2

namespace OMA.P_oeis_a267483_c2

open Polynomial
open OMA.S_oeis_a267483_c2

/-! ### Part 1: `rowPoly m n = (bigG m n).coeff m` -/

private lemma eval_zero_iterate_deriv {R : Type*} [CommSemiring R] (p : R[X]) (m : ℕ) :
    (derivative^[m] p).eval 0 = (m.factorial : R) * p.coeff m := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

private lemma rowPoly_eq_coeff (m n : ℕ) : rowPoly m n = (bigG m n).coeff m := by
  unfold rowPoly
  rw [eval_zero_iterate_deriv]
  have hcast : ((m.factorial : ℚ[X])) = C (m.factorial : ℚ) := by simp
  rw [hcast, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity : (m.factorial : ℚ) ≠ 0),
    map_one, one_mul]

/-! ### Part 2: Degree bound on `chebHalf` and `(bigG m n).coeff m` -/

private lemma chebHalf_natDegree_le (k : ℕ) : (chebHalf k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebHalf, Chebyshev.T_zero]
    | 1 =>
      unfold chebHalf
      rw [Nat.cast_one, Chebyshev.T_one, X_comp]
      exact (natDegree_C_mul_le _ _).trans (by simp)
    | m + 2 =>
      unfold chebHalf
      have hrec := Chebyshev.T_add_two ℚ (m : ℤ)
      rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
      rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]
      have h0 : ((Chebyshev.T ℚ (m : ℤ)).comp (C (1 / 2 : ℚ) * X)).natDegree ≤ m := ih m (by omega)
      have h1 : ((Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℚ) * X)).natDegree ≤ m + 1 :=
        ih (m + 1) (by omega)
      refine (natDegree_sub_le _ _).trans (max_le ?_ (h0.trans (by omega)))
      refine natDegree_mul_le.trans ?_
      have hlin : (2 : ℚ[X]) * (C (1 / 2 : ℚ) * X) = X := by
        rw [← mul_assoc, show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
        norm_num
      have h2c : ((2 : ℕ) : ℚ[X]) = 2 := by norm_num
      rw [h2c]
      have h2x' : ((2 : ℚ[X]) * (C (1 / 2 : ℚ) * X)).natDegree ≤ 1 := by
        rw [hlin]; simp
      omega

private lemma prod_factor_deg (N j : ℕ) (hj : j ≤ 2 * N) :
    ((∏ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (chebHalf k)) : Polynomial ℚ[X]).coeff j).natDegree ≤
      (min j (2 * N - j)) * (2 * N - min j (2 * N - j) + 1) / 2 := by
  induction N generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    set P : Polynomial ℚ[X] := ∏ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (chebHalf k))
    have hc : ((1 + X ^ 2 + 2 * X * C (chebHalf (N + 1))) * P).coeff j =
        P.coeff j +
        (if 2 ≤ j then P.coeff (j - 2) else 0) +
        (if 1 ≤ j then 2 * chebHalf (N + 1) * P.coeff (j - 1) else 0) := by
      rw [show (1 + X ^ 2 + 2 * X * C (chebHalf (N + 1))) * P =
          P + X ^ 2 * P + X * (2 * C (chebHalf (N + 1)) * P) by ring]
      simp only [coeff_add, coeff_X_pow_mul']
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.le_add_left, ↓reduceIte, coeff_X_mul]
        rw [show (2 * C (chebHalf (N + 1)) * P).coeff j' = 2 * chebHalf (N + 1) * P.coeff j' by
          rw [show (2 * C (chebHalf (N + 1)) : Polynomial ℚ[X]) = C (2 * chebHalf (N + 1)) by
            simp [map_mul, map_ofNat], coeff_C_mul]]
        simp
    rw [hc]
    have hdeg_P_van : ∀ u : ℕ, 2 * N < u → P.coeff u = 0 := fun u hu => by
      have hd : P.natDegree ≤ 2 * N := by
        refine (natDegree_prod_le _ _).trans ?_
        calc ∑ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (chebHalf k) : Polynomial ℚ[X]).natDegree
            ≤ ∑ _k ∈ Finset.Icc 1 N, 2 := Finset.sum_le_sum fun k _ => by
              refine (natDegree_add_le _ _).trans (max_le
                ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) ?_)
              refine natDegree_mul_le.trans ?_
              have : (2 * X : Polynomial ℚ[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
              have : (C (chebHalf k) : Polynomial ℚ[X]).natDegree = 0 := natDegree_C _
              omega
          _ = 2 * N := by simp [Nat.card_Icc]; ring
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    set s' : ℕ := min j (2 * (N + 1) - j)
    have hs'_le : s' ≤ N + 1 := by omega
    have hmono : ∀ a b M : ℕ, a ≤ b → b ≤ M → a * (2 * M - a + 1) ≤ b * (2 * M - b + 1) := by
      intro a b M hab hb
      zify [show a ≤ 2 * M by omega, show b ≤ 2 * M by omega]
      nlinarith
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · by_cases h1 : j ≤ 2 * N
        · refine (ih j h1).trans (Nat.div_le_div_right ?_)
          set s0 : ℕ := min j (2 * N - j)
          have hs0_le_s' : s0 ≤ s' := by omega
          calc s0 * (2 * N - s0 + 1)
              ≤ s0 * (2 * (N + 1) - s0 + 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ s' * (2 * (N + 1) - s' + 1) := hmono s0 s' (N + 1) hs0_le_s' hs'_le
        · simp [hdeg_P_van j (by omega)]
      · split_ifs with h2
        · have h1 : j - 2 ≤ 2 * N := by omega
          refine (ih (j - 2) h1).trans (Nat.div_le_div_right ?_)
          set s2 : ℕ := min (j - 2) (2 * N - (j - 2))
          have hs2_le_s' : s2 ≤ s' := by omega
          calc s2 * (2 * N - s2 + 1)
              ≤ s2 * (2 * (N + 1) - s2 + 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ s' * (2 * (N + 1) - s' + 1) := hmono s2 s' (N + 1) hs2_le_s' hs'_le
        · simp
    · split_ifs with h1
      · by_cases h2 : j - 1 ≤ 2 * N
        · have hih := ih (j - 1) h2
          set s1 : ℕ := min (j - 1) (2 * N - (j - 1))
          have hs1 : s1 + 1 = s' := by omega
          refine natDegree_mul_le.trans ?_
          have hch : (2 * chebHalf (N + 1)).natDegree ≤ N + 1 :=
            natDegree_mul_le.trans (by
              have : (2 : ℚ[X]).natDegree = 0 := by simp
              have := chebHalf_natDegree_le (N + 1)
              omega)
          have hadd : (N + 1) + s1 * (2 * N - s1 + 1) / 2 ≤ s' * (2 * (N + 1) - s' + 1) / 2 := by
            have heq : 2 * (N + 1) + s1 * (2 * N - s1 + 1) = s' * (2 * (N + 1) - s' + 1) := by
              rw [← hs1]
              have hle1 : s1 ≤ 2 * N := by omega
              have hle2 : s1 + 1 ≤ 2 * (N + 1) := by omega
              zify [hle1, hle2]
              ring
            omega
          omega
        · simp [hdeg_P_van (j - 1) (by omega)]
      · simp

private lemma rowPoly_natDegree_le (m n : ℕ) : (rowPoly m n).natDegree ≤ g m n := by
  rw [rowPoly_eq_coeff]
  set N := n + (m - m % 2) / 2
  set P : Polynomial ℚ[X] := ∏ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (chebHalf k))
  have hdeg_P_van : ∀ u : ℕ, 2 * N < u → P.coeff u = 0 := fun u hu => by
    have hd : P.natDegree ≤ 2 * N := by
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 N, (1 + X ^ 2 + 2 * X * C (chebHalf k) : Polynomial ℚ[X]).natDegree
          ≤ ∑ _k ∈ Finset.Icc 1 N, 2 := Finset.sum_le_sum fun k _ => by
            refine (natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) ?_)
            refine natDegree_mul_le.trans ?_
            have : (2 * X : Polynomial ℚ[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
            have : (C (chebHalf k) : Polynomial ℚ[X]).natDegree = 0 := natDegree_C _
            omega
        _ = 2 * N := by simp [Nat.card_Icc]; ring
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hbig : (bigG m n).coeff m = P.coeff m + (if 1 ≤ m then P.coeff (m - 1) else 0) := by
    change ((1 + X) * P).coeff m = _
    rw [show (1 + X) * P = P + X * P by ring, coeff_add]
    cases m with
    | zero => simp
    | succ m' => simp [coeff_X_mul]
  rw [hbig]
  have hbound : ∀ j : ℕ, (j = m ∨ j + 1 = m) → (P.coeff j).natDegree ≤ g m n := by
    intro j hj
    by_cases hle : j ≤ 2 * N
    · refine (prod_factor_deg N j hle).trans ?_
      set s := min j (2 * N - j)
      have hs_mono : ∀ a b : ℕ, a ≤ b → b ≤ N → a * (2 * N - a + 1) ≤ b * (2 * N - b + 1) := by
        intro a b hab hb
        zify [show a ≤ 2 * N by omega, show b ≤ 2 * N by omega]
        nlinarith
      have hs_bound : ∀ a : ℕ, s ≤ a → s ≤ 2 * N + 1 - a → a ≤ 2 * N →
          s * (2 * N - s + 1) ≤ a * (2 * N - a + 1) := by
        intro a ha hsym_le ha2
        by_cases hleN : a ≤ N
        · exact hs_mono s a ha hleN
        · have hsym : 2 * N + 1 - a ≤ N := by omega
          calc s * (2 * N - s + 1)
              ≤ (2 * N + 1 - a) * (2 * N - (2 * N + 1 - a) + 1) := hs_mono s (2 * N + 1 - a) hsym_le hsym
            _ = a * (2 * N - a + 1) := by
                rw [show 2 * N - (2 * N + 1 - a) + 1 = a by omega,
                    show 2 * N - a + 1 = 2 * N + 1 - a by omega, mul_comm]
      unfold g
      by_cases hodd : m % 2 = 1
      · simp only [hodd, ↓reduceIte]
        set r := m / 2
        have hm : m = 2 * r + 1 := by omega
        have hN : N = n + r := by omega
        rw [hm] at hj ⊢
        rcases hj with rfl | hjm
        · by_cases hrn : r ≤ n
          · have h1 := hs_bound (2 * r + 1) (by omega) (by omega) (by omega)
            rw [show 2 * N - (2 * r + 1) + 1 = 2 * n by omega] at h1
            exact Nat.div_le_of_le_mul (by linarith)
          · have h1 := hs_bound (2 * n) (by omega) (by omega) (by omega)
            rw [show 2 * N - 2 * n + 1 = 2 * r + 1 by omega] at h1
            exact Nat.div_le_of_le_mul (by linarith)
        · have hj_eq : j = 2 * r := by omega
          subst hj_eq
          by_cases hrn : r ≤ n
          · have h1 := hs_bound (2 * r) (by omega) (by omega) (by omega)
            rw [show 2 * N - 2 * r + 1 = 2 * n + 1 by omega] at h1
            exact Nat.div_le_of_le_mul (by nlinarith)
          · have h1 := hs_bound (2 * n) (by omega) (by omega) (by omega)
            rw [show 2 * N - 2 * n + 1 = 2 * r + 1 by omega] at h1
            exact Nat.div_le_of_le_mul (by nlinarith)
      · simp only [hodd, ↓reduceIte]
        set r := m / 2
        have hm : m = 2 * r := by omega
        have hN : N = n + r := by omega
        rw [hm] at hj ⊢
        have hg_val : (2 * n + 1) * (2 * r) / 2 = r * (2 * n + 1) := by
          rw [show (2 * n + 1) * (2 * r) = 2 * (r * (2 * n + 1)) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [hg_val]
        rcases hj with rfl | hjm
        · by_cases hrn : r ≤ n
          · have h1 := hs_bound (2 * r) (by omega) (by omega) (by omega)
            rw [show 2 * N - 2 * r + 1 = 2 * n + 1 by omega] at h1
            exact Nat.div_le_of_le_mul (by nlinarith)
          · have h1 := hs_bound (2 * n) (by omega) (by omega) (by omega)
            rw [show 2 * N - 2 * n + 1 = 2 * r + 1 by omega] at h1
            exact Nat.div_le_of_le_mul (by nlinarith)
        · have hj_eq : j = 2 * r - 1 := by omega
          have hr1 : 1 ≤ r := by omega
          subst hj_eq
          by_cases hrn : r ≤ n + 1
          · have h1 := hs_bound (2 * r - 1) (by omega) (by omega) (by omega)
            rw [show 2 * N - (2 * r - 1) + 1 = 2 * n + 2 by omega] at h1
            exact Nat.div_le_of_le_mul (by zify [show 1 ≤ 2 * r by omega] at h1 ⊢; nlinarith)
          · have h1 := hs_bound (2 * n + 1) (by omega) (by omega) (by omega)
            rw [show 2 * N - (2 * n + 1) + 1 = 2 * r by omega] at h1
            exact Nat.div_le_of_le_mul (by nlinarith)
    · rw [hdeg_P_van j (by omega)]; simp
  refine (natDegree_add_le _ _).trans (max_le (hbound m (Or.inl rfl)) ?_)
  split_ifs with hm
  · exact hbound (m - 1) (Or.inr (by omega))
  · simp

/-! ### Part 3: Dual q-Pascal rule and Gauss's q-binomial theorem -/

private lemma gauss_eq_zero_of_lt : ∀ a b : ℕ, a < b → gauss a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp [gauss, gauss_eq_zero_of_lt a b (by omega), gauss_eq_zero_of_lt a (b + 1) (by omega)]

private lemma gauss_absorb (M m : ℕ) (hm : m ≤ M) :
    (1 - X ^ (m + 1)) * gauss M (m + 1) = (1 - X ^ (M - m)) * gauss M m := by
  induction M generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; simp [gauss]
  | succ M ih =>
    have hg : gauss (M + 1) (m + 1) = gauss M m + X ^ (m + 1) * gauss M (m + 1) := rfl
    cases m with
    | zero =>
      have h0 : gauss M 0 = 1 := by cases M <;> rfl
      have h1 := ih 0 (Nat.zero_le M)
      rw [h0, mul_one, Nat.sub_zero, pow_one] at h1
      rw [hg, h0, show gauss (M + 1) 0 = 1 from rfl, Nat.sub_zero, pow_one, mul_one]
      linear_combination X * h1
    | succ m' =>
      have hg' : gauss (M + 1) (m' + 1) = gauss M m' + X ^ (m' + 1) * gauss M (m' + 1) := rfl
      by_cases hle : m' + 1 ≤ M
      · have h1 := ih m' (by omega)
        have h2 := ih (m' + 1) hle
        have hsub1 : M - m' = (M - (m' + 1)) + 1 := by omega
        have hsub2 : M + 1 - (m' + 1) = M - m' := by omega
        rw [hg, hg', hsub2, mul_add,
          show (1 - X ^ (m' + 2)) * (X ^ (m' + 2) * gauss M (m' + 2)) =
            X ^ (m' + 2) * ((1 - X ^ (m' + 2)) * gauss M (m' + 2)) by ring,
          h2, mul_add,
          show (1 - X ^ (M - m')) * gauss M m' = (1 - X ^ (m' + 1)) * gauss M (m' + 1) by
            exact h1.symm]
        rw [show (X : ℤ[X]) ^ (m' + 2) = X ^ (m' + 1) * X by rw [pow_succ], hsub1, pow_succ]
        ring
      · have hM : M = m' := by omega
        subst hM
        rw [hg, hg', Nat.sub_self, pow_zero, sub_self, zero_mul,
          gauss_eq_zero_of_lt M (M + 1) (by omega), gauss_eq_zero_of_lt M (M + 2) (by omega)]
        simp

private lemma gauss_dual_pascal (M m : ℕ) :
    gauss (M + 1) (m + 1) = X ^ (M - m) * gauss M m + gauss M (m + 1) := by
  by_cases hm : m ≤ M
  · have hg : gauss (M + 1) (m + 1) = gauss M m + X ^ (m + 1) * gauss M (m + 1) := rfl
    rw [hg]
    linear_combination -gauss_absorb M m hm
  · rw [gauss_eq_zero_of_lt (M + 1) (m + 1) (by omega), gauss_eq_zero_of_lt M m (by omega),
        gauss_eq_zero_of_lt M (m + 1) (by omega)]
    simp

private lemma q_binomial (M : ℕ) :
    ∏ j ∈ Finset.range M, (1 + C (X ^ j : ℚ[X]) * X : Polynomial ℚ[X]) =
      ∑ m ∈ Finset.range (M + 1),
        C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ m := by
  induction M with
  | zero => simp [gauss]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    have hsum2 : ∑ m ∈ Finset.range (M + 1),
          C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ m *
            (C (X ^ M : ℚ[X]) * X) =
        ∑ m ∈ Finset.range (M + 1),
          C (X ^ (M + m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hC : (C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) : Polynomial ℚ[X]) *
            C (X ^ M) =
          C (X ^ (M + m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) := by
        rw [← map_mul, pow_add]; congr 1; ring
      rw [show C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ m *
              (C (X ^ M) * X) =
            (C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * C (X ^ M)) *
              (X ^ m * X) by ring, hC, ← pow_succ]
    rw [hsum2]
    ext k
    rw [coeff_add, finsetSum_coeff, finsetSum_coeff, finsetSum_coeff]
    have hc1 : ∑ m ∈ Finset.range (M + 1),
        (C (X ^ (m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ m).coeff k =
        if k ≤ M then X ^ (k * (k - 1) / 2) * (gauss M k).map (Int.castRingHom ℚ) else 0 := by
      simp only [coeff_C_mul, coeff_X_pow]
      by_cases hk : k ≤ M
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
        · intro m _ hne; simp only [if_neg (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        exact Finset.sum_eq_zero fun m hm => by
          rw [Finset.mem_range] at hm; simp only [if_neg (show k ≠ m by omega), mul_zero]
    have hc2 : ∑ m ∈ Finset.range (M + 1),
        (C (X ^ (M + m * (m - 1) / 2) * (gauss M m).map (Int.castRingHom ℚ)) * X ^ (m + 1)).coeff k =
        if 1 ≤ k ∧ k - 1 ≤ M then
          X ^ (M + (k - 1) * (k - 2) / 2) * (gauss M (k - 1)).map (Int.castRingHom ℚ) else 0 := by
      simp only [coeff_C_mul, coeff_X_pow]
      by_cases hk : 1 ≤ k ∧ k - 1 ≤ M
      · rw [if_pos hk, Finset.sum_eq_single (k - 1)]
        · simp only [if_pos (show k = k - 1 + 1 by omega), mul_one,
            show k - 1 - 1 = k - 2 by omega]
        · intro m _ hne; simp only [if_neg (show k ≠ m + 1 by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        exact Finset.sum_eq_zero fun m hm => by
          rw [Finset.mem_range] at hm; simp only [if_neg (show k ≠ m + 1 by omega), mul_zero]
    have hcR : ∑ m ∈ Finset.range (M + 2),
        (C (X ^ (m * (m - 1) / 2) * (gauss (M + 1) m).map (Int.castRingHom ℚ)) * X ^ m).coeff k =
        if k ≤ M + 1 then X ^ (k * (k - 1) / 2) * (gauss (M + 1) k).map (Int.castRingHom ℚ) else 0 := by
      simp only [coeff_C_mul, coeff_X_pow]
      by_cases hk : k ≤ M + 1
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
        · intro m _ hne; simp only [if_neg (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        exact Finset.sum_eq_zero fun m hm => by
          rw [Finset.mem_range] at hm; simp only [if_neg (show k ≠ m by omega), mul_zero]
    rw [hc1, hc2, hcR]
    cases k with
    | zero => simp [gauss]
    | succ m =>
      by_cases hm : m ≤ M
      · simp only [show m + 1 ≤ M + 1 by omega, show 1 ≤ m + 1 by omega,
          Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega, hm, and_self, ↓reduceIte]
        rw [gauss_dual_pascal M m]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
        have hexp : M + m * (m - 1) / 2 = (m + 1) * m / 2 + (M - m) := by
          have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
            cases m with
            | zero => simp
            | succ r =>
              have h1 : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
              rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
          omega
        by_cases hle : m + 1 ≤ M
        · rw [if_pos hle, hexp, pow_add]; ring
        · have hzero : gauss M (m + 1) = 0 := by
            clear * - hle
            have : ∀ a b : ℕ, a < b → gauss a b = 0 := by
              intro a
              induction a with
              | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
              | succ a iha =>
                intro b hb; cases b with
                | zero => omega
                | succ b' => simp [gauss, iha b' (by omega), iha (b' + 1) (by omega)]
            exact this M (m + 1) (by omega)
          simp only [if_neg hle, hzero, Polynomial.map_zero, mul_zero, add_zero, zero_add]
          rw [hexp, pow_add]; ring
      · simp [show ¬ m + 1 ≤ M by omega, show ¬ m + 1 ≤ M + 1 by omega, hm]

/-! ### Part 4: Chebyshev identity in `RatFunc ℚ` and main theorem -/

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (m : ℕ) :
    (p.comp (C c * X)).coeff m = c ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    simp only [monomial_comp, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases h : n = m
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

private lemma two_eval_chebHalf (k : ℕ) :
    let q : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) X
    let ev : ℚ[X] →+* RatFunc ℚ := eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (q + q⁻¹)
    2 * ev (chebHalf k) = q ^ k + (q⁻¹) ^ k := by
  intro q ev
  have hq0 : q ≠ 0 := by
    intro h
    exact X_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa [q] using h))
  have hev_rat : ∀ c : ℚ, ev (C c) = algebraMap ℚ (RatFunc ℚ) c := fun c =>
    eval₂_C _ _
  have hev_X : ev X = q + q⁻¹ := eval₂_X _ _
  have h2half : ev (C (1 / 2 : ℚ) * X) = (q + q⁻¹) / 2 := by
    rw [map_mul, hev_rat, hev_X]
    have hhalf : algebraMap ℚ (RatFunc ℚ) (1 / 2 : ℚ) = (2 : RatFunc ℚ)⁻¹ := by
      simp [map_ofNat]
    rw [hhalf]; ring
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [chebHalf, Chebyshev.T_zero]
      ring
    | 1 =>
      rw [chebHalf, Nat.cast_one, Chebyshev.T_one, X_comp, h2half]
      ring
    | m + 2 =>
      have hrec := Chebyshev.T_add_two ℚ (m : ℤ)
      rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold chebHalf at h1 h0 ⊢
      rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp,
          map_sub, map_mul, map_mul, show ev ((2 : ℕ) : ℚ[X]) = 2 by rw [map_natCast]; norm_num, h2half]
      have hstep : 2 * (2 * ((q + q⁻¹) / 2) * ev ((Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℚ) * X)) -
            ev ((Chebyshev.T ℚ (m : ℤ)).comp (C (1 / 2 : ℚ) * X))) =
          (q + q⁻¹) * (2 * ev ((Chebyshev.T ℚ ((m + 1 : ℕ) : ℤ)).comp (C (1 / 2 : ℚ) * X))) -
            2 * ev ((Chebyshev.T ℚ (m : ℤ)).comp (C (1 / 2 : ℚ) * X)) := by ring
      rw [hstep, h1, h0, show q ^ (m + 1) = q ^ m * q by rw [pow_succ],
        show q ^ (m + 2) = q ^ m * q ^ 2 by rw [pow_add],
        show (q⁻¹) ^ (m + 1) = (q⁻¹) ^ m * q⁻¹ by rw [pow_succ],
        show (q⁻¹) ^ (m + 2) = (q⁻¹) ^ m * (q⁻¹) ^ 2 by rw [pow_add]]
      have hqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
      linear_combination ((q⁻¹) ^ m + q ^ m) * hqi - ((q⁻¹) ^ m * q⁻¹ + q ^ m * q) * 0

private lemma ev_cleared {d : ℕ} (p : ℚ[X]) (hd : p.natDegree ≤ d) :
    let q : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) X
    let ev : ℚ[X] →+* RatFunc ℚ := eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (q + q⁻¹)
    q ^ d * ev p = algebraMap ℚ[X] (RatFunc ℚ)
      (∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (1 + X ^ 2) ^ k * X ^ (d - k)) := by
  intro q ev
  have hq0 : q ≠ 0 := by
    intro h
    exact X_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa [q] using h))
  have hqr : q * (q + q⁻¹) = 1 + q ^ 2 := by field_simp [hq0]; ring
  change q ^ d * p.eval₂ (algebraMap ℚ (RatFunc ℚ)) (q + q⁻¹) = _
  rw [eval₂_eq_sum_range' (f := algebraMap ℚ (RatFunc ℚ)) (x := q + q⁻¹) (p := p) (n := d + 1) (Nat.lt_succ_of_le hd), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp hk
  have hC : algebraMap ℚ[X] (RatFunc ℚ) (C (p.coeff k)) = algebraMap ℚ (RatFunc ℚ) (p.coeff k) := by
    change algebraMap ℚ[X] (RatFunc ℚ) (algebraMap ℚ ℚ[X] (p.coeff k)) = _
    rw [← IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ)]
  simp only [map_mul, map_pow, map_add, map_one, hC]
  calc q ^ d * (algebraMap ℚ (RatFunc ℚ) (p.coeff k) * (q + q⁻¹) ^ k)
      = algebraMap ℚ (RatFunc ℚ) (p.coeff k) * ((q ^ k * q ^ (d - k)) * (q + q⁻¹) ^ k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]; ring
    _ = algebraMap ℚ (RatFunc ℚ) (p.coeff k) * ((q * (q + q⁻¹)) ^ k * q ^ (d - k)) := by
        rw [mul_pow]; ring
    _ = algebraMap ℚ (RatFunc ℚ) (p.coeff k) * (1 + q ^ 2) ^ k * q ^ (d - k) := by
        rw [hqr]; ring

private lemma main_general (m n : ℕ) :
    ∑ k ∈ Finset.range (g m n + 1),
      C ((rowPoly m n).coeff k) * (1 + X ^ 2) ^ k * X ^ (g m n - k) =
    (gauss (2 * n + m + 1 - m % 2) m).map (Int.castRingHom ℚ) := by
  let q : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) X
  let ev : ℚ[X] →+* RatFunc ℚ := eval₂RingHom (algebraMap ℚ (RatFunc ℚ)) (q + q⁻¹)
  have hq0 : q ≠ 0 := by
    intro h
    exact X_ne_zero (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa [q] using h))
  set N : ℕ := n + (m - m % 2) / 2
  have hM : 2 * N + 1 = 2 * n + m + 1 - m % 2 := by omega
  have hpow : m * N = g m n + m * (m - 1) / 2 := by
    unfold g
    by_cases hodd : m % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hsub : m - 1 = 2 * ((m - 1) / 2) := by omega
      have htri : m * (m - 1) / 2 = m * ((m - 1) / 2) := by
        nth_rw 1 [hsub]
        rw [show m * (2 * ((m - 1) / 2)) = 2 * (m * ((m - 1) / 2)) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [htri, show N = n + (m - 1) / 2 by omega]; ring
    · simp only [hodd, ↓reduceIte]
      have heven : m = 2 * (m / 2) := by omega
      set r := m / 2
      have hN : N = n + r := by omega
      rw [hN, heven]
      cases r with
      | zero => simp
      | succ r' =>
        have h1 : (2 * n + 1) * (2 * (r' + 1)) / 2 = (2 * n + 1) * (r' + 1) := by
          rw [show (2 * n + 1) * (2 * (r' + 1)) = 2 * ((2 * n + 1) * (r' + 1)) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        have h2 : 2 * (r' + 1) * (2 * (r' + 1) - 1) / 2 = (r' + 1) * (2 * r' + 1) := by
          rw [show 2 * (r' + 1) * (2 * (r' + 1) - 1) = 2 * ((r' + 1) * (2 * r' + 1)) by
            rw [show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega]; ring,
            Nat.mul_div_cancel_left _ (by omega)]
        rw [h1, h2]; ring
  have hprod_eq : ((bigG m n).map ev).comp (C (q ^ N) * X) =
      ∏ j ∈ Finset.range (2 * N + 1), (1 + C (q ^ j) * X) := by
    have hfac : ∀ k ∈ Finset.Icc 1 N,
        (1 + (C (q ^ N) * X) ^ 2 + (2 : Polynomial (RatFunc ℚ)) * (C (q ^ N) * X) * C (ev (chebHalf k))) =
          (1 + C (q ^ (N + k)) * X) * (1 + C (q ^ (N - k)) * X) := fun k hk => by
      rw [Finset.mem_Icc] at hk
      have hch := two_eval_chebHalf k
      change 2 * ev (chebHalf k) = q ^ k + (q⁻¹) ^ k at hch
      have hpow_sub : q ^ N * (q⁻¹) ^ k = q ^ (N - k) := by
        have h1 : q ^ N = q ^ (N - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.2]
        rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
      have hpow_add : q ^ N * q ^ k = q ^ (N + k) := (pow_add q N k).symm
      calc 1 + (C (q ^ N) * X) ^ 2 + (2 : Polynomial (RatFunc ℚ)) * (C (q ^ N) * X) * C (ev (chebHalf k))
          = 1 + (C (q ^ N) * X) ^ 2 + C (q ^ N) * X * C (2 * ev (chebHalf k)) := by
            rw [show (2 : Polynomial (RatFunc ℚ)) = C 2 from (map_ofNat C 2).symm, map_mul, map_ofNat]; ring
        _ = 1 + C (q ^ N * q ^ N) * X ^ 2 + C (q ^ N * (q ^ k + (q⁻¹) ^ k)) * X := by
            rw [hch, map_mul, map_mul]; ring
        _ = 1 + C (q ^ (N + k) * q ^ (N - k)) * X ^ 2 +
              C (q ^ (N + k) + q ^ (N - k)) * X := by
            rw [mul_add, hpow_add, hpow_sub]
            have hqq : q ^ N * q ^ N = q ^ (N + k) * q ^ (N - k) := by
              rw [← pow_add, ← pow_add, show N + k + (N - k) = N + N by have := hk.2; omega]
            rw [hqq]
        _ = (1 + C (q ^ (N + k)) * X) * (1 + C (q ^ (N - k)) * X) := by
            rw [map_mul, map_add]; ring
    have hbig_map : ((bigG m n).map ev).comp (C (q ^ N) * X) =
        (1 + C (q ^ N) * X) * ∏ k ∈ Finset.Icc 1 N,
          (1 + (C (q ^ N) * X) ^ 2 + (2 : Polynomial (RatFunc ℚ)) * (C (q ^ N) * X) * C (ev (chebHalf k))) := by
      unfold bigG
      rw [show n + (m - m % 2) / 2 = N from rfl]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_ofNat, map_C,
        mul_comp, add_comp, one_comp, X_comp, prod_comp, pow_comp, ofNat_comp, C_comp,
        Nat.cast_ofNat]
    rw [hbig_map, Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    have hsplit_range : Finset.range (2 * N + 1) =
        insert N (((Finset.Icc 1 N).image (fun k => N + k)) ∪
          ((Finset.Icc 1 N).image (fun k => N - k))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hj
        by_cases h1 : j = N
        · exact Or.inl h1
        · right
          by_cases h2 : N < j
          · exact Or.inl ⟨j - N, ⟨by omega, by omega⟩, by omega⟩
          · exact Or.inr ⟨N - j, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨_, hk⟩, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩) <;> omega
    rw [hsplit_range, Finset.prod_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; push Not
        exact ⟨fun k hk _ => by omega, fun k hk _ => by omega⟩),
      Finset.prod_union (by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h1 with ⟨k1, ⟨_, _⟩, rfl⟩
        rcases h2 with ⟨k2, ⟨_, _⟩, h⟩
        omega),
      Finset.prod_image (fun a _ b _ h => by omega),
      Finset.prod_image (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]
  have hqb : ∏ j ∈ Finset.range (2 * N + 1), (1 + C (q ^ j) * X) =
      ∑ k ∈ Finset.range (2 * N + 2),
        C (q ^ (k * (k - 1) / 2) * algebraMap ℚ[X] (RatFunc ℚ)
          ((gauss (2 * N + 1) k).map (Int.castRingHom ℚ))) * X ^ k := by
    have hmap := congrArg (Polynomial.map (algebraMap ℚ[X] (RatFunc ℚ))) (q_binomial (2 * N + 1))
    simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, map_C, Polynomial.map_sum] at hmap
    simpa [q, map_mul, map_pow, map_X] using hmap
  rw [hqb] at hprod_eq
  have hcoeff := congrArg (fun p : Polynomial (RatFunc ℚ) => p.coeff m) hprod_eq
  rw [coeff_comp_C_mul_X, coeff_map, ← rowPoly_eq_coeff, ← pow_mul, mul_comm N m] at hcoeff
  have hm_le : m ≤ 2 * N + 1 := by omega
  have hrhs : (∑ k ∈ Finset.range (2 * N + 2),
        C (q ^ (k * (k - 1) / 2) * algebraMap ℚ[X] (RatFunc ℚ)
          ((gauss (2 * N + 1) k).map (Int.castRingHom ℚ))) * X ^ k).coeff m =
      q ^ (m * (m - 1) / 2) * algebraMap ℚ[X] (RatFunc ℚ)
        ((gauss (2 * N + 1) m).map (Int.castRingHom ℚ)) := by
    rw [finsetSum_coeff, Finset.sum_eq_single m]
    · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
    · intro k _ hne
      simp only [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hrhs, hpow, pow_add, mul_comm (q ^ g m n) (q ^ (m * (m - 1) / 2)), mul_assoc] at hcoeff
  have hcancel : q ^ g m n * ev (rowPoly m n) =
      algebraMap ℚ[X] (RatFunc ℚ) ((gauss (2 * N + 1) m).map (Int.castRingHom ℚ)) :=
    mul_left_cancel₀ (pow_ne_zero _ hq0) hcoeff
  rw [ev_cleared (rowPoly m n) (rowPoly_natDegree_le m n)] at hcancel
  have hres := IsFractionRing.injective ℚ[X] (RatFunc ℚ) hcancel
  rwa [hM] at hres

end OMA.P_oeis_a267483_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267483_c2.main :=
  ⟨fun n => OMA.P_oeis_a267483_c2.main_general 2 n, OMA.P_oeis_a267483_c2.main_general⟩
