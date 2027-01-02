import OMAStatements.S_mo_401426_c2

open Polynomial OMA.S_mo_401426_c2

private theorem total {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (h : k ≤ n) :
    (n.choose k : ℝ) * productMean x k = (Finset.univ.val.map x).esymm k := by
  rw [productMean, Finset.esymm_map_val, mul_div_cancel₀]
  exact_mod_cast (Nat.choose_pos h).ne'

private theorem dispersion (a b c : ℝ) (h : a+b+c ≠ 0) :
    b^2 - 4*a*c = 2*(a+b+c)^2 *
      (windowMean a b c * (1-windowMean a b c/2) - windowVar a b c) := by
  unfold windowVar windowMean
  dsimp
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_401426_c2.main := by
  intro n x hn
  let s := Finset.univ.val.map x
  let q := (s.map fun r => X - C r).prod
  have hs : s.card = n := by simp [s]
  have hd : deletedProductSum x = derivative q := by
    simp only [q, s, Multiset.map_map, Function.comp_def, Finset.prod_map_val,
      derivative_prod_finset, deletedProductSum, derivative_X_sub_C, mul_one]
  have hq : q.natDegree = n := (natDegree_multiset_prod_X_sub_C_eq_card s).trans hs
  have hc : ∀ i : ℕ, i < n →
      (deletedProductSum x).coeff i = (-1)^(n-(i+1)) * mass x i := by
    intro i hi
    rw [hd, coeff_derivative, show q.coeff (i+1) = _ from
      s.prod_X_sub_C_coeff (show i+1 ≤ s.card by omega), hs, mass, total x _ (by omega)]
    dsimp [s]
    ring
  refine ⟨by rw [hd, natDegree_derivative, hq], ?_, hc, ?_, ?_⟩
  · rw [hd, splits_iff_card_roots]
    have hr : q.roots.card = n := by rw [show q.roots = s from roots_multiset_prod_X_sub_C s, hs]
    have := card_roots_le_derivative q
    have := card_roots' q.derivative
    rw [natDegree_derivative, hq] at *
    omega
  · intro k hk hkn
    have hm : ∀ r, (n : ℝ) * moment x r = ∑ j, x j ^ r := by
      intro r
      rw [moment, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    have ht := congrArg (MvPolynomial.aeval x)
      (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at ht
    dsimp only
    rw [total x k hkn, ht]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [total x a.1 ((Finset.mem_filter.mp ha).2.le.trans hkn), hm]
  · intro i hi
    dsimp only
    have he : (deletedProductSum x).coeff (i+1)^2 -
        4 * (deletedProductSum x).coeff i * (deletedProductSum x).coeff (i+2) =
        mass x (i+1)^2 - 4 * mass x i * mass x (i+2) := by
      rw [hc _ (by omega), hc _ (by omega), hc _ hi,
        show n-(i+1) = n-(i+2+1)+2 by omega, pow_add,
        mul_pow, ← pow_mul, mul_comm (n-(i+1+1)) 2, pow_mul]
      ring_nf
      simp
    refine ⟨he, ?_, ?_⟩
    · intro hx
      have hp : ∀ j, 0 ≤ mass x j := by
        intro j
        unfold mass productMean
        have hsum : 0 ≤ ∑ s ∈ Finset.univ.powersetCard (n-(j+1)), ∏ l ∈ s, x l :=
          Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun l _ => hx l
        positivity
      exact ⟨hp _, hp _, hp _⟩
    · intro h
      rw [he, dispersion _ _ _ h]
      have hp : 0 < 2 * (mass x i + mass x (i+1) + mass x (i+2))^2 := by positivity
      exact ⟨rfl, (mul_nonneg_iff_of_pos_left hp).trans sub_nonneg,
        (mul_eq_zero.trans (or_iff_right hp.ne')).trans (sub_eq_zero.trans eq_comm)⟩
