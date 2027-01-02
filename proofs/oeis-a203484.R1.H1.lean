import OMAReductions.R_oeis_a203484_R1

/-! Cubic generalized factorials of Shevelev and Moses. The leading coefficient gives the lower bound for the binary valuation. Newton identities and Bernoulli denominators give the matching upper bound. -/
section

open Polynomial Finset

noncomputable def powerSum (e : ℕ) : ℚ[X] :=
  ∑ i ∈ range (e+1), C (bernoulli' i * (e+1).choose i / (e+1)) * X^(e+1-i)

lemma eval_powerSum (k e : ℕ) : (powerSum e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  refine Eq.trans ?_ (sum_Ico_pow k e).symm
  simp only [powerSum, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_congr rfl fun _ _ => by ring

/-- Newton identities for complete homogeneous sums, by induction on the number of variables. -/
lemma newton (c : ℕ → ℚ) (v P : ℕ → ℕ → ℚ) (h0 : ∀ k, v 0 k = 1) (hv : ∀ m, v (m+1) 0 = 0)
    (hP0 : ∀ b, P b 0 = 0) (hv1 : ∀ m k, v (m+1) (k+1) = v (m+1) k + c k * v m (k+1))
    (hP : ∀ b k, P b (k+1) = P b k + c k^(b+1)) (n k : ℕ) :
    v (n+1) k * (n+1) = ∑ p ∈ antidiagonal n, v p.1 k * P p.2 k := by
  have hx (k m) : v m (k+1) = ∑ p ∈ antidiagonal m, v p.1 k * c k^p.2 := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hv1, ih, Nat.sum_antidiagonal_succ', mul_sum, pow_zero, mul_one]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => simp [hv, hP0]
    | succ k ih =>
      simp [h0] at ih ⊢
      rw [hv1, hP, h0, ih]; ring
  | succ m ihm =>
    induction k with
    | zero => simp [hv, hP0]
    | succ k ih =>
      have e : ∑ p ∈ antidiagonal m, v (p.1+1) (k+1) * P p.2 (k+1) =
          ∑ p ∈ antidiagonal m, v (p.1+1) k * P p.2 k
          + c k * ∑ p ∈ antidiagonal m, v (p.1+1) k * c k^p.2
          + c k * ∑ p ∈ antidiagonal m, v p.1 (k+1) * P p.2 (k+1) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by rw [hv1, hP]; ring
      have h := hx k (m+1)
      rw [Nat.sum_antidiagonal_succ] at h ih ⊢
      simp only [h0, one_mul] at h ih ⊢
      rw [e, hv1, hP]
      push_cast at ih ⊢
      linear_combination ih + c k * h + c k * ihm (k+1)

lemma newton_poly (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * C (n+1 : ℚ) = ∑ p ∈ antidiagonal n, Q p.1 * powerSum (3*(p.2+1)) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_finsetSum, eval_powerSum]
  exact newton (fun k => ((k+1 : ℕ) : ℚ)^3) (fun a k => (Q a).eval (k : ℚ))
    (fun b k => ∑ i ∈ Icc 1 k, (i : ℚ)^(3*(b+1))) (by simp [h0])
    (fun m => by simpa using hQ m 0) (by simp)
    (fun m k => by rw [hQ, hQ, sum_Icc_succ_top (by omega)])
    (fun b k => by rw [sum_Icc_succ_top (by omega), pow_mul ((k+1 : ℕ) : ℚ)]) n k

lemma powerSum_deg (e : ℕ) : (powerSum e).natDegree ≤ e+1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The leading coefficient of `Q n` comes from a single term of the Newton identity. -/
lemma lead (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    (Q n).natDegree ≤ 4*n ∧ (Q n).coeff (4*n) * (4^n * n.factorial) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      have h := newton_poly Q h0 hQ n
      have hd (p) (hp : p ∈ antidiagonal n) :
          (Q p.1 * powerSum (3*(p.2+1))).natDegree ≤ 4*n+4 - p.2 := by
        simp at hp
        have := (ih p.1 (by omega)).1
        have := powerSum_deg (3*(p.2+1))
        exact natDegree_mul_le.trans (by omega)
      constructor
      · rw [← natDegree_mul_C (show (n+1 : ℚ) ≠ 0 by positivity), h]
        exact natDegree_sum_le_of_forall_le _ _ fun p hp => (hd p hp).trans (by omega)
      · have h1 := congrArg (coeff · (4*n+4)) h
        have h4 : (powerSum 3).coeff 4 = 1/4 := by
          norm_num [powerSum, sum_range_succ, coeff_X_pow]
        simp only [coeff_mul_C, finsetSum_coeff] at h1
        rw [sum_eq_single (n, 0)] at h1
        · erw [coeff_mul_add_eq_of_natDegree_le (ih n (by omega)).1 (powerSum_deg 3), h4] at h1
          rw [show 4*(n+1) = 4*n+4 by omega, Nat.factorial_succ, pow_succ]
          push_cast
          linear_combination (ih n (by omega)).2 + 4 * (4^n * (n.factorial : ℚ)) * h1
        · intro p hp hne
          refine coeff_eq_zero_of_natDegree_lt ((hd p hp).trans_lt ?_)
          have : p.2 ≠ 0 := fun h => hne (Prod.ext (show p.1 = n by
            simp at hp; omega) h)
          omega
        · simp

lemma two_bernoulli (j : ℕ) : 2 * bernoulli' j ∈ (Rat.padicValuation 2).integer := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [bernoulli'_eq_bernoulli, (even_two_mul k).neg_one_pow, one_mul, eq_sub_of_add_eq hz.symm,
      mul_sub, mul_sum]
    refine sub_mem (mul_mem (ofNat_mem _ 2) (intCast_mem _ z)) (sum_mem fun q hq => ?_)
    have hq := (mem_filter.mp hq).2.1
    rcases hq.eq_two_or_odd' with rfl | h
    · norm_num
    · exact mul_mem (ofNat_mem _ 2) (Rat.padicValuation_le_one_iff.mpr
        (by simp [hq.ne_zero, h.not_two_dvd_nat]))
  · cases k with
    | zero => norm_num
    | succ k => simp [bernoulli'_eq_zero_of_odd (odd_two_mul_add_one (k+1)) (by omega)]

lemma dyadic_scalar (j : ℕ) (hj : 2 ≤ j) :
    (4^j / (2*(3*(j : ℚ)+1))) ∈ (Rat.padicValuation 2).integer := by
  have hs : 3*j+1 < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*j+1 ≠ 0 by omega)
  have hk : k < 2*j := (Nat.pow_lt_pow_iff_right one_lt_two).mp (by
    rw [pow_mul]; exact (Nat.le_of_dvd (by omega) ⟨m, h⟩).trans_lt hs)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hk
  have h' : 3*(j : ℚ)+1 = 2^k * m := by exact_mod_cast h
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  rw [h', show (4 : ℚ)^j = 2^(k+l+1) by rw [← hl, pow_mul]; norm_num,
    show (2 : ℚ)^(k+l+1) / (2*(2^k * m)) = 2^l * (m : ℚ)⁻¹ by
      rw [pow_succ, pow_add]; field_simp]
  refine mul_mem (pow_mem (ofNat_mem _ 2) _) (Rat.padicValuation_le_one_iff.mpr ?_)
  rw [Rat.inv_natCast_den, if_neg hm.pos.ne']
  exact hm.not_two_dvd_nat

lemma dyadic_powerSum (j : ℕ) :
    (4 : ℚ[X])^(j+1) * powerSum (3*(j+1)) ∈ lifts (Rat.padicValuation 2).integer.subtype := by
  cases j with
  | zero =>
    have h : 4 * powerSum 3 = X^2 * (X+1)^2 := by
      apply Polynomial.funext; intro x
      norm_num [powerSum, sum_range_succ, bernoulli'_two, bernoulli'_three, Nat.choose,
        eval_finsetSum]
      ring
    rw [zero_add, pow_one, mul_one, h]
    exact mul_mem (X_pow_mem_lifts _ _) (pow_mem (add_mem (X_mem_lifts _) (one_mem _)) _)
  | succ j =>
    rw [powerSum, mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, show (4 : ℚ[X])^(j+1+1) = C (4^(j+1+1)) by simp [C_ofNat], ← map_mul]
    refine mul_mem (C'_mem_lifts ⟨⟨_, ?_⟩, rfl⟩) (X_pow_mem_lifts _ _)
    convert mul_mem (mul_mem (dyadic_scalar (j+2) (by omega)) (two_bernoulli i))
      (natCast_mem _ ((3*(j+2)+1).choose i)) using 1
    push_cast
    change _ * _ = (_ : ℚ)
    field_simp
    ring_nf

/-- Clearing the Newton factorials leaves 2-integral coefficients. -/
lemma scaled (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    ((4^n * n.factorial : ℕ) : ℚ[X]) * Q n ∈ lifts (Rat.padicValuation 2).integer.subtype := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0, one_mem]
    | succ n =>
      rw [show ((4^(n+1) * (n+1).factorial : ℕ) : ℚ[X]) * Q (n+1) =
          4^(n+1) * n.factorial * (Q (n+1) * C (n+1 : ℚ)) by
        rw [Nat.factorial_succ, map_add, map_one, C_eq_natCast]; push_cast; ring,
        newton_poly Q h0 hQ, mul_sum]
      refine sum_mem fun p hp => ?_
      simp at hp
      obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial (show p.1 ≤ n by omega)
      convert mul_mem (mul_mem (ih p.1 (by omega)) (dyadic_powerSum p.2)) (natCast_mem _ t) using 1
      rw [ht, show n+1 = p.1+(p.2+1) by omega]; push_cast; ring

lemma den_bound (c : ℚ) {D : ℕ} (hD : D ≠ 0) (h : (D : ℚ) * c ∈ (Rat.padicValuation 2).integer) :
    c.den.factorization 2 ≤ D.factorization 2 := by
  have hu := Rat.padicValuation_le_one_iff.mp h
  have hd := Rat.mul_den_dvd (D : ℚ)⁻¹ (D * c)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hD), Rat.inv_natCast_den, if_neg hD] at hd
  have := (Nat.factorization_le_iff_dvd c.den_nz (mul_ne_zero hD (Rat.den_nz _))).mpr hd 2
  rwa [Nat.factorization_mul hD (Rat.den_nz _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu, add_zero] at this

theorem OMA.solution : OMA.R_oeis_a203484_R1.H1 := fun Q hQ n => by
  have hD : 4^n * n.factorial ≠ 0 := by positivity
  have hl : (Q n).coeff (4*n) = ((4^n * n.factorial : ℕ) : ℚ)⁻¹ := by
    push_cast; exact eq_inv_of_mul_eq_one_left (lead Q hQ.1 hQ.2 n).2
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
  refine le_antisymm ?_ ((Nat.factorization_le_iff_dvd hD
    (OMA.R_oeis_a203484_R1.g_ne Q n)).mpr ?_ 2)
  · rw [OMA.S_oeis_a203484.gfact, factorization_lcm fun _ _ => Rat.den_nz _]
    refine Finset.sup_le fun i _ => den_bound _ hD ?_
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp (scaled Q hQ.1 hQ.2 n) i
    rw [← C_eq_natCast, coeff_C_mul] at hx
    exact hx ▸ x.2
  · have h : ((Q n).coeff (4*n)).den = 4^n * n.factorial := by
      rw [hl, Rat.inv_natCast_den, if_neg hD]
    rw [← h]
    exact dvd_lcm (f := fun j => ((Q n).coeff j).den)
      (mem_range_succ_iff.mpr (le_natDegree_of_ne_zero (by rw [hl]; positivity)))

end
