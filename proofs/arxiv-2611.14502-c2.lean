import OMAStatements.S_arxiv_2611_14502_c2

namespace OMA.P_arxiv_2611_14502_c2

open OMA.S_arxiv_2611_14502_c2 Polynomial Finset
open scoped BigOperators

private lemma my_natDegree_X_add_C_le {R : Type*} [CommRing R] (a : R) :
    (X + C a : R[X]).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))

private lemma my_natDegree_C_mul_X_le {R : Type*} [CommRing R] (a : R) :
    (C a * X : R[X]).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le

private lemma my_coeff_X_mul' {R : Type*} [CommRing R] (P : R[X]) (n : ℕ) :
    (X * P).coeff n = if n = 0 then 0 else P.coeff (n - 1) := by
  cases n with
  | zero => simp [Polynomial.coeff_X_mul_zero]
  | succ m => simp [Polynomial.coeff_X_mul]

/-! ### Basic facts for primes `p ≥ 5` -/

private lemma natCast_ne_zero_of_lt {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  exact absurd (Nat.le_of_dvd hk0 hd) (not_le_of_gt hkp)

private lemma two_ne_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)

private lemma three_ne_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (k := 3) (by omega) (by omega)

private lemma four_ne_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (k := 4) (by omega) (by omega)

private lemma six_ne_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [show (6 : ZMod p) = 2 * 3 by norm_num]
  exact mul_ne_zero (two_ne_zero p hp h5) (three_ne_zero p hp h5)

private lemma sixteen_ne_zero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (16 : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [show (16 : ZMod p) = 4 * 4 by norm_num]
  exact mul_ne_zero (four_ne_zero p hp h5) (four_ne_zero p hp h5)

private lemma r_cast_eq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (((p - 1) / 2 : ℕ) : ZMod p) = -(2 : ZMod p)⁻¹ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero p hp h5
  have hodd : 2 * ((p - 1) / 2) + 1 = p := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hsum : 2 * (((p - 1) / 2 : ℕ) : ZMod p) + 1 = 0 := by
    have := congrArg (fun m : ℕ => (m : ZMod p)) hodd
    simpa [Nat.cast_add, Nat.cast_mul] using this
  apply mul_left_cancel₀ h2
  rw [mul_neg, mul_inv_cancel₀ h2]
  linear_combination hsum

/-! ### Part 1 & 2: Truncated coefficients and Dwork mod `p` congruence -/

private lemma centralBinom_succ_mul (k : ℕ) :
    (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
  unfold Nat.centralBinom
  have h1 : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k :=
    Nat.choose_succ_right_eq (2 * k + 1) k |>.symm |> fun _ => by
      rw [Nat.add_one_mul_choose_eq]
  have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have := Nat.choose_succ_right_eq (2 * k) k
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
      congr 1; omega
    have hadd := Nat.add_one_mul_choose_eq (2 * k) k
    rw [hsym] at hadd
    omega
  have h3 : (2 * (k + 1)).choose (k + 1) = (2 * k + 2).choose (k + 1) := by ring_nf
  rw [h3]
  have hstep : (k + 1) * (k + 1) * (2 * k + 2).choose (k + 1) =
      (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    calc (k + 1) * (k + 1) * (2 * k + 2).choose (k + 1)
        = (k + 1) * ((2 * k + 2).choose (k + 1) * (k + 1)) := by ring
      _ = (k + 1) * ((2 * k + 2) * (2 * k + 1).choose k) := by rw [h1]
      _ = (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by ring
      _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [h2]
      _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (by linarith)

private lemma centralBinom_div_four_eq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ k : ℕ, k ≤ (p - 1) / 2 →
      ((k.centralBinom : ℕ) : ZMod p) * ((4 : ZMod p) ^ k)⁻¹ =
        (-1 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero p hp h5
  have h4 := four_ne_zero p hp h5
  have hr := r_cast_eq p hp h5
  set r := (p - 1) / 2
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ r := by omega
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ hk1_ne
    have hcb : ((k + 1 : ℕ) : ZMod p) * (((k + 1).centralBinom : ℕ) : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * ((k.centralBinom : ℕ) : ZMod p) := by
      have := congrArg (fun m : ℕ => (m : ZMod p)) (centralBinom_succ_mul k)
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hch : ((k + 1 : ℕ) : ZMod p) * ((r.choose (k + 1) : ℕ) : ZMod p) =
        ((r : ZMod p) - (k : ZMod p)) * ((r.choose k : ℕ) : ZMod p) := by
      have := congrArg (fun m : ℕ => (m : ZMod p)) (Nat.choose_succ_right_eq r k)
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ r)] at this
      linear_combination this
    have h4pow : ((4 : ZMod p) ^ (k + 1))⁻¹ = ((4 : ZMod p) ^ k)⁻¹ * (4 : ZMod p)⁻¹ := by
      rw [pow_succ, mul_inv]
    calc ((k + 1 : ℕ) : ZMod p) * ((((k + 1).centralBinom : ℕ) : ZMod p) * ((4 : ZMod p) ^ (k + 1))⁻¹)
        = (((k + 1 : ℕ) : ZMod p) * (((k + 1).centralBinom : ℕ) : ZMod p)) *
            (((4 : ZMod p) ^ k)⁻¹ * (4 : ZMod p)⁻¹) := by rw [h4pow]; ring
      _ = (2 * (2 * (k : ZMod p) + 1) * (4 : ZMod p)⁻¹) *
            (((k.centralBinom : ℕ) : ZMod p) * ((4 : ZMod p) ^ k)⁻¹) := by rw [hcb]; ring
      _ = (2 * (2 * (k : ZMod p) + 1) * (4 : ZMod p)⁻¹) *
            ((-1 : ZMod p) ^ k * ((r.choose k : ℕ) : ZMod p)) := by rw [ih hk']
      _ = (-1 : ZMod p) ^ k * (-((r : ZMod p) - (k : ZMod p))) * ((r.choose k : ℕ) : ZMod p) := by
            have hfac : 2 * (2 * (k : ZMod p) + 1) * (4 : ZMod p)⁻¹ = -((r : ZMod p) - (k : ZMod p)) := by
              rw [hr]; field_simp [h2, h4]; ring
            rw [hfac]; ring
      _ = (-1 : ZMod p) ^ (k + 1) *
            (((k + 1 : ℕ) : ZMod p) * ((r.choose (k + 1) : ℕ) : ZMod p)) := by
            rw [hch, pow_succ]; ring
      _ = ((k + 1 : ℕ) : ZMod p) *
            ((-1 : ZMod p) ^ (k + 1) * ((r.choose (k + 1) : ℕ) : ZMod p)) := by ring

private lemma centralBinom_eq_zero_mid (p : ℕ) (hp : p.Prime) (k : ℕ)
    (hlo : (p - 1) / 2 < k) (hhi : k < p) :
    ((k.centralBinom : ℕ) : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  have hd : p ∣ (2 * k).factorial := hp.dvd_factorial.mpr (by omega)
  have hcb : k.centralBinom * (k.factorial * k.factorial) = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    have heq : 2 * k - k = k := by omega
    rw [heq] at this
    simpa [Nat.centralBinom, mul_assoc] using this
  have hnd : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]; omega
  rw [← hcb] at hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact h1
  · rcases hp.dvd_mul.mp h2 with h3 | h4
    · exact absurd h3 hnd
    · exact absurd h4 hnd

private lemma coeffF_trunc (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) (hk : k < p) :
    coeffF p k =
      if k ≤ (p - 1) / 2 then ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 else 0 := by
  unfold coeffF
  split_ifs with h
  · haveI : Fact p.Prime := ⟨hp⟩
    have h4 := centralBinom_div_four_eq p hp h5 k h
    have hsq := congrArg (fun x : ZMod p => x ^ 2) h4
    have h16 : ((16 : ZMod p) ^ k)⁻¹ = (((4 : ZMod p) ^ k)⁻¹) ^ 2 := by
      rw [show (16 : ZMod p) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul,
        sq ((4 : ZMod p) ^ k), mul_inv_rev, ← sq]
    rw [h16]
    calc ((k.centralBinom : ℕ) : ZMod p) ^ 2 * (((4 : ZMod p) ^ k)⁻¹) ^ 2
        = (((k.centralBinom : ℕ) : ZMod p) * ((4 : ZMod p) ^ k)⁻¹) ^ 2 := by ring
      _ = ((-1 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p)) ^ 2 := hsq
      _ = ((-1 : ZMod p) ^ 2) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      _ = ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 := by norm_num
  · rw [centralBinom_eq_zero_mid p hp k (by omega) hk]; simp

private lemma coeff_comp_X_pow (p : ℕ) (hp : p.Prime) (P : (ZMod p)[X]) (i : ℕ) :
    (P.comp (X ^ p)).coeff i = if p ∣ i then P.coeff (i / p) else 0 := by
  have hp0 : 0 < p := hp.pos
  induction P using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihf, ihg, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h1 : i = p * n
    · have hd : p ∣ i := ⟨n, h1⟩
      have hn : n = i / p := by rw [h1, Nat.mul_div_cancel_left n hp0]
      rw [if_pos h1, if_pos hd, if_pos hn, mul_one]
    · rw [if_neg h1, mul_zero]
      by_cases hd : p ∣ i
      · rcases hd with ⟨m, rfl⟩
        have hn : n ≠ m := fun h => h1 (by rw [h])
        rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp0, if_neg hn]
      · rw [if_neg hd]

private lemma frobenius_mul_coeff (p : ℕ) (hp : p.Prime) (P Q : (ZMod p)[X])
    (hQ : Q.natDegree < p) (a b : ℕ) (hb : b < p) :
    (P.comp (X ^ p) * Q).coeff (a * p + b) = P.coeff a * Q.coeff b := by
  have hp0 : 0 < p := hp.pos
  rw [Polynomial.coeff_mul]
  have hmem : (a * p, b) ∈ Finset.HasAntidiagonal.antidiagonal (a * p + b) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (a * p, b)]
  · rw [coeff_comp_X_pow p hp P (a * p)]
    simp [Nat.mul_div_cancel a hp0]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_comp_X_pow p hp P x.1]
    split_ifs with hd
    · rcases hd with ⟨k, hk⟩
      have hx2 : x.2 ≥ p := by
        by_contra hlt
        push_neg at hlt
        have hmod : (p * k + x.2) % p = (a * p + b) % p := by rw [← hk, hx]
        have hb' : x.2 = b := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt,
            mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hmod
          exact hmod
        have hx1 : x.1 = a * p := by omega
        exact hne (Prod.ext hx1 hb')
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQ hx2)]
      simp
    · simp
  · intro h; exact (h hmem).elim

private lemma centralBinom_mul_p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (hb : b < p) :
    (((a * p + b).centralBinom : ℕ) : ZMod p) =
      ((a.centralBinom : ℕ) : ZMod p) *
        if b ≤ (p - 1) / 2 then ((b.centralBinom : ℕ) : ZMod p) else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcb_coeff : ∀ m : ℕ, ((X + 1 : (ZMod p)[X]) ^ (2 * m)).coeff m =
      ((m.centralBinom : ℕ) : ZMod p) := fun m => by
    rw [Polynomial.coeff_X_add_one_pow]; rfl
  have hfrob : (X + 1 : (ZMod p)[X]) ^ p = (X + 1 : (ZMod p)[X]).comp (X ^ p) := by
    rw [add_pow_char, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, one_pow]
  rw [← hcb_coeff (a * p + b)]
  split_ifs with hbr
  · have h2b : 2 * b < p := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    have heq : (X + 1 : (ZMod p)[X]) ^ (2 * (a * p + b)) =
        ((X + 1 : (ZMod p)[X]) ^ (2 * a)).comp (X ^ p) * (X + 1 : (ZMod p)[X]) ^ (2 * b) := by
      rw [show 2 * (a * p + b) = p * (2 * a) + 2 * b by ring, pow_add, pow_mul, hfrob,
        Polynomial.pow_comp]
    rw [heq, frobenius_mul_coeff p hp _ _ (by
        have hd : ((X + 1 : (ZMod p)[X]) ^ (2 * b)).natDegree ≤ 2 * b := by
          calc ((X + 1 : (ZMod p)[X]) ^ (2 * b)).natDegree
              ≤ (2 * b) * (X + 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow_le
            _ ≤ (2 * b) * 1 := Nat.mul_le_mul_left _ (my_natDegree_X_add_C_le 1)
            _ = 2 * b := mul_one _
        omega) a b hb, hcb_coeff a, hcb_coeff b]
  · have hlo : p ≤ 2 * b := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      omega
    set c := 2 * b - p
    have hc_lt_b : c < b := by omega
    have hc_lt_p : c < p := by omega
    have h2ab : 2 * (a * p + b) = p * (2 * a + 1) + c := by
      calc 2 * (a * p + b) = 2 * a * p + 2 * b := by ring
        _ = 2 * a * p + (p + (2 * b - p)) := by rw [Nat.add_sub_cancel' hlo]
        _ = p * (2 * a + 1) + c := by simp only [c]; ring
    have heq : (X + 1 : (ZMod p)[X]) ^ (2 * (a * p + b)) =
        ((X + 1 : (ZMod p)[X]) ^ (2 * a + 1)).comp (X ^ p) * (X + 1 : (ZMod p)[X]) ^ c := by
      rw [h2ab, pow_add, pow_mul, hfrob, Polynomial.pow_comp]
    rw [heq, frobenius_mul_coeff p hp _ _ (by
        have hd : ((X + 1 : (ZMod p)[X]) ^ c).natDegree ≤ c := by
          calc ((X + 1 : (ZMod p)[X]) ^ c).natDegree
              ≤ c * (X + 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow_le
            _ ≤ c * 1 := Nat.mul_le_mul_left _ (my_natDegree_X_add_C_le 1)
            _ = c := mul_one _
        omega) a b hb]
    have hzero : ((X + 1 : (ZMod p)[X]) ^ c).coeff b = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hd : ((X + 1 : (ZMod p)[X]) ^ c).natDegree ≤ c := by
        calc ((X + 1 : (ZMod p)[X]) ^ c).natDegree
            ≤ c * (X + 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow_le
          _ ≤ c * 1 := Nat.mul_le_mul_left _ (my_natDegree_X_add_C_le 1)
          _ = c := mul_one _
      omega
    rw [hzero, mul_zero, mul_zero]

private lemma coeffF_mul_p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) (hb : b < p) :
    coeffF p (a * p + b) = coeffF p a * coeffF p b := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold coeffF
  have h16p : (16 : ZMod p) ^ (a * p + b) = (16 : ZMod p) ^ a * (16 : ZMod p) ^ b := by
    rw [pow_add, mul_comm a p, pow_mul, ZMod.pow_card]
  rw [centralBinom_mul_p p hp h5 a b hb, h16p, mul_inv]
  split_ifs with hbr
  · ring
  · simp [centralBinom_eq_zero_mid p hp b (by omega) hb]

private lemma H_coeff (p : ℕ) (k : ℕ) :
    (H p).coeff k = ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 := by
  unfold H
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : k < (p - 1) / 2 + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hk; exact (hk (Finset.mem_range.mpr h)).elim
  · rw [Finset.sum_eq_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro j hj
      have : k ≠ j := by
        rw [Finset.mem_range] at hj; omega
      simp [this]

private lemma dwork_mod_p (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    F p = (H p : PowerSeries (ZMod p)) * Fpow p := by
  have hp0 : 0 < p := hp.pos
  ext n
  rw [PowerSeries.coeff_mul]
  have hdiv : n = (n / p) * p + n % p := by
    have := Nat.div_add_mod n p; linarith
  have hmod : n % p < p := Nat.mod_lt n hp0
  have hmem : (n % p, (n / p) * p) ∈ Finset.HasAntidiagonal.antidiagonal n := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  rw [Finset.sum_eq_single (n % p, (n / p) * p)]
  · rw [show (PowerSeries.coeff n) (F p) = coeffF p n from PowerSeries.coeff_mk n _,
      show (PowerSeries.coeff (n % p)) (H p : PowerSeries (ZMod p)) = (H p).coeff (n % p) from
        Polynomial.coeff_coe (H p) (n % p),
      show (PowerSeries.coeff ((n / p) * p)) (Fpow p) = coeffF p (n / p) by
        rw [Fpow, PowerSeries.coeff_mk]
        simp [Nat.mul_div_cancel (n / p) hp0],
      H_coeff]
    have hmul : coeffF p n = coeffF p (n / p) * coeffF p (n % p) := by
      conv_lhs => rw [hdiv]
      exact coeffF_mul_p p hp h5 (n / p) (n % p) hmod
    rw [hmul, coeffF_trunc p hp h5 (n % p) hmod]
    split_ifs with h
    · rw [mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Fpow, PowerSeries.coeff_mk]
    split_ifs with hd
    · rcases hd with ⟨a, ha⟩
      have hx1_ge : (p - 1) / 2 + 1 ≤ x.1 := by
        by_contra hlt
        push_neg at hlt
        have hx1_lt : x.1 < p := by omega
        have hm : (x.1 + p * a) % p = n % p := by rw [← ha, hx]
        have hx1 : x.1 = n % p := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1_lt] at hm
          exact hm
        have hx2 : x.2 = (n / p) * p := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [Polynomial.coeff_coe, H_coeff, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · simp
  · intro h; exact (h hmem).elim

/-! ### Part 3 & 4: `LM` identity and Picard–Fuchs ODE for `H p` -/

private lemma lm_identity (p : ℕ) :
    4 * Lpoly p ^ 3 - Mpoly p ^ 2 = 27 * Dpoly p := by
  unfold Lpoly Mpoly Dpoly; ring

private lemma pf_ode_H (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Polynomial.X * (1 - Polynomial.X) * (H p).derivative.derivative +
      (1 - 2 * Polynomial.X) * (H p).derivative -
      Polynomial.C ((4 : ZMod p)⁻¹) * H p = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero p hp h5
  have h4 := four_ne_zero p hp h5
  have hr := r_cast_eq p hp h5
  set r := (p - 1) / 2
  ext n
  have hch_rel : ((n + 1 : ℕ) : ZMod p) ^ 2 * (H p).coeff (n + 1) =
      ((r : ZMod p) - (n : ZMod p)) ^ 2 * (H p).coeff n := by
    simp only [H_coeff]
    have hnat : (n + 1) * r.choose (n + 1) = (r - n) * r.choose n := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have hcast : ((n + 1 : ℕ) : ZMod p) * ((r.choose (n + 1) : ℕ) : ZMod p) =
        ((r : ZMod p) - (n : ZMod p)) * ((r.choose n : ℕ) : ZMod p) := by
      by_cases hle : n ≤ r
      · have := congrArg (fun m : ℕ => (m : ZMod p)) hnat
        simpa [Nat.cast_mul, Nat.cast_sub hle] using this
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hsq := congrArg (fun x : ZMod p => x ^ 2) hcast
    simpa [mul_pow] using hsq
  have hcoeff_H' : ∀ m : ℕ, (H p).derivative.coeff m = ((m + 1 : ℕ) : ZMod p) * (H p).coeff (m + 1) :=
    fun m => by rw [Polynomial.coeff_derivative]; push_cast; ring
  have hcoeff_H'' : ∀ m : ℕ, (H p).derivative.derivative.coeff m =
      ((m + 1 : ℕ) : ZMod p) * ((m + 2 : ℕ) : ZMod p) * (H p).coeff (m + 2) :=
    fun m => by rw [Polynomial.coeff_derivative, hcoeff_H']; push_cast; ring
  have ht1 : (X * (1 - X) * (H p).derivative.derivative).coeff n =
      (n : ZMod p) * ((n + 1 : ℕ) : ZMod p) * (H p).coeff (n + 1) -
      (if n = 0 then 0 else ((n - 1 : ℕ) : ZMod p) * (n : ZMod p) * (H p).coeff n) := by
    rw [show X * (1 - X) * (H p).derivative.derivative =
        X * (H p).derivative.derivative - X ^ 2 * (H p).derivative.derivative by ring,
      Polynomial.coeff_sub, my_coeff_X_mul', Polynomial.coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [hcoeff_H'']
      | succ k =>
        have hle2 : 2 ≤ k + 2 := by omega
        simp only [Nat.succ_ne_zero, hle2, ↓reduceIte, Nat.add_sub_cancel,
          show k + 2 - 2 = k by omega, hcoeff_H'']
  have ht2 : ((1 - 2 * X) * (H p).derivative).coeff n =
      ((n + 1 : ℕ) : ZMod p) * (H p).coeff (n + 1) -
      2 * (n : ZMod p) * (H p).coeff n := by
    rw [show (1 - 2 * X) * (H p).derivative =
        (H p).derivative - C (2 : ZMod p) * (X * (H p).derivative) by rw [Polynomial.C_ofNat]; ring,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, my_coeff_X_mul', hcoeff_H']
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcoeff_H']
      push_cast; ring
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, ht1, ht2,
    Polynomial.coeff_zero]
  have hrm : ((r : ZMod p) - (n : ZMod p)) ^ 2 = (n : ZMod p) ^ 2 + (n : ZMod p) + (4 : ZMod p)⁻¹ := by
    rw [hr]; field_simp [h2, h4]; ring
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, ↓reduceIte, sub_zero, zero_add, Nat.cast_one, one_mul,
      zero_pow (by omega : 2 ≠ 0)] at hch_rel hrm ⊢
    linear_combination hch_rel + hrm * (H p).coeff 0
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hch_rel hrm ⊢
    have hlin : (m : ZMod p) * ((m + 1 : ℕ) : ZMod p) + 2 * ((m + 1 : ℕ) : ZMod p) + (4 : ZMod p)⁻¹ =
        ((m + 1 : ℕ) : ZMod p) ^ 2 + ((m + 1 : ℕ) : ZMod p) + (4 : ZMod p)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    have hmul : ((m + 1 : ℕ) : ZMod p) * ((m + 2 : ℕ) : ZMod p) + ((m + 2 : ℕ) : ZMod p) =
        ((m + 2 : ℕ) : ZMod p) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
    rw [show m + 1 + 1 = m + 2 by omega] at hch_rel ⊢
    linear_combination hch_rel + hrm * (H p).coeff (m + 1) +
      hmul * (H p).coeff (m + 2) - hlin * (H p).coeff (m + 1)

/-! ### Part 5 & 6: Endpoints, symmetries, monicity, degree, squarefreeness of `H p` -/

private lemma H_eval_zero (p : ℕ) : (H p).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, H_coeff]; simp

private lemma choose_p_sub_one (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  set S : (ZMod p)[X] := ∑ j ∈ Finset.range p, C ((-1 : ZMod p) ^ j) * X ^ j
  have hgeom : (X + 1 : (ZMod p)[X]) * S = X ^ p + 1 := by
    have hS : S = ∑ j ∈ Finset.range p, (-X : (ZMod p)[X]) ^ j := by
      unfold S
      refine Finset.sum_congr rfl fun j _ => ?_
      have hneg : ∀ t : ℕ, (-1 : (ZMod p)[X]) ^ t = C ((-1 : ZMod p) ^ t) := fun t => by
        induction t with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_succ, iht, map_mul, map_neg, map_one]
      rw [← hneg, ← mul_pow, ← neg_eq_neg_one_mul]
    have h1 := geom_sum_mul_neg (-X : (ZMod p)[X]) p
    have hpodd : Odd p := hp.odd_of_ne_two hodd
    rw [← hS, show (1 - (-X : (ZMod p)[X])) = X + 1 by ring,
      hpodd.neg_pow, sub_neg_eq_add, show (1 : (ZMod p)[X]) + X ^ p = X ^ p + 1 by ring] at h1
    rw [mul_comm]; exact h1
  have hpow : (X + 1 : (ZMod p)[X]) * (X + 1) ^ (p - 1) = X ^ p + 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, add_pow_char, one_pow]
  have heq : (X + 1 : (ZMod p)[X]) ^ (p - 1) = S :=
    mul_left_cancel₀ (by simpa using Polynomial.X_add_C_ne_zero (1 : ZMod p)) (hpow.trans hgeom.symm)
  have hc := congrArg (fun P : (ZMod p)[X] => P.coeff k) heq
  rw [Polynomial.coeff_X_add_one_pow] at hc
  rw [hc]
  simp only [S, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact (h (Finset.mem_range.mpr hk)).elim

private lemma vandermonde_choose_sq (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), r.choose k ^ 2 = (2 * r).choose r := by
  have hv := Nat.add_choose_eq r r r
  have hsum : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal r, r.choose ij.1 * r.choose ij.2 =
      ∑ k ∈ Finset.range (r + 1), r.choose k ^ 2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.choose i * r.choose j)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_symm (by omega : k ≤ r), sq]
  rw [show 2 * r = r + r by ring, hv, hsum]

private lemma H_eval_one (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (H p).eval 1 = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  unfold H
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  have hnat : ∑ k ∈ Finset.range ((p - 1) / 2 + 1), ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 =
      ((∑ k ∈ Finset.range ((p - 1) / 2 + 1), ((p - 1) / 2).choose k ^ 2 : ℕ) : ZMod p) := by
    push_cast; rfl
  rw [hnat, vandermonde_choose_sq]
  have h2r : 2 * ((p - 1) / 2) = p - 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  rw [h2r]
  exact choose_p_sub_one p hp (by omega) ((p - 1) / 2) (by omega)

private lemma H_natDegree (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (H p).natDegree = (p - 1) / 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [H_coeff, Nat.choose_eq_zero_of_lt hn]; simp
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [H_coeff, Nat.choose_self]; simp

private lemma H_monic (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (H p).Monic := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, H_natDegree p hp h5, H_coeff, Nat.choose_self]
  simp

private lemma H_reverse (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (H p).reverse = H p := by
  ext k
  rw [Polynomial.coeff_reverse, H_natDegree p hp h5]
  by_cases h : k ≤ (p - 1) / 2
  · rw [Polynomial.revAt_le h, H_coeff, H_coeff, Nat.choose_symm h]
  · push_neg at h
    rw [Polynomial.revAt_eq_self_of_lt h, H_coeff, Nat.choose_eq_zero_of_lt h]

private lemma pf_ode_comp_one_sub {p : ℕ} {Q : (ZMod p)[X]}
    (hQ : X * (1 - X) * Q.derivative.derivative + (1 - 2 * X) * Q.derivative -
      C ((4 : ZMod p)⁻¹) * Q = 0) :
    X * (1 - X) * (Q.comp (1 - X)).derivative.derivative +
      (1 - 2 * X) * (Q.comp (1 - X)).derivative -
      C ((4 : ZMod p)⁻¹) * (Q.comp (1 - X)) = 0 := by
  have hd1 : (Q.comp (1 - X)).derivative = -(Q.derivative.comp (1 - X)) := by
    rw [Polynomial.derivative_comp]
    have : (1 - X : (ZMod p)[X]).derivative = -1 := by simp
    rw [this]; ring
  have hd2 : (Q.comp (1 - X)).derivative.derivative = Q.derivative.derivative.comp (1 - X) := by
    rw [hd1, Polynomial.derivative_neg, Polynomial.derivative_comp]
    have : (1 - X : (ZMod p)[X]).derivative = -1 := by simp
    rw [this]; ring
  have hc := congrArg (fun P : (ZMod p)[X] => P.comp (1 - X)) hQ
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.C_comp, Polynomial.zero_comp,
    show (2 : (ZMod p)[X]).comp (1 - X) = 2 by
      simpa using Polynomial.C_comp (a := (2 : ZMod p)) (q := 1 - X)] at hc
  rw [hd2, hd1]
  linear_combination hc

private lemma H_comp_one_sub (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (H p).comp (1 - X) = C ((-1 : ZMod p) ^ ((p - 1) / 2)) * H p := by
  haveI : Fact p.Prime := ⟨hp⟩
  set r := (p - 1) / 2
  set Q : (ZMod p)[X] := (H p).comp (1 - X) - C ((-1 : ZMod p) ^ r) * H p
  have hQ_deg : Q.natDegree ≤ r := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · calc ((H p).comp (1 - X)).natDegree
          ≤ (H p).natDegree * (1 - X : (ZMod p)[X]).natDegree := Polynomial.natDegree_comp_le
        _ ≤ r * 1 := Nat.mul_le_mul (le_of_eq (H_natDegree p hp h5)) (by
            have : (1 - X : (ZMod p)[X]) = C 1 + C (-1) * X := by
              simp only [map_one, map_neg]; ring
            rw [this]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact my_natDegree_C_mul_X_le (-1))
        _ = r := mul_one r
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq (H_natDegree p hp h5))
  have hQ_ode : X * (1 - X) * Q.derivative.derivative + (1 - 2 * X) * Q.derivative -
      C ((4 : ZMod p)⁻¹) * Q = 0 := by
    have h1 := pf_ode_comp_one_sub (pf_ode_H p hp h5)
    have h2 := pf_ode_H p hp h5
    change X * (1 - X) * ((H p).comp (1 - X) - C ((-1 : ZMod p) ^ r) * H p).derivative.derivative +
      (1 - 2 * X) * ((H p).comp (1 - X) - C ((-1 : ZMod p) ^ r) * H p).derivative -
      C ((4 : ZMod p)⁻¹) * ((H p).comp (1 - X) - C ((-1 : ZMod p) ^ r) * H p) = 0
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
    linear_combination h1 - C ((-1 : ZMod p) ^ r) * h2
  have hQ_zero_0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_one,
      Polynomial.eval_X, sub_zero, H_eval_one p hp h5, Polynomial.eval_mul, Polynomial.eval_C,
      H_eval_zero, mul_one, sub_self, r]
  have hQ_coeffs : ∀ n : ℕ, n < p → Q.coeff n = 0 := by
    intro n
    induction n with
    | zero => intro _; exact hQ_zero_0
    | succ m ih =>
      intro hm
      have hcoeff_Q' : ∀ k : ℕ, Q.derivative.coeff k = ((k + 1 : ℕ) : ZMod p) * Q.coeff (k + 1) :=
        fun k => by rw [Polynomial.coeff_derivative]; push_cast; ring
      have hcoeff_Q'' : ∀ k : ℕ, Q.derivative.derivative.coeff k =
          ((k + 1 : ℕ) : ZMod p) * ((k + 2 : ℕ) : ZMod p) * Q.coeff (k + 2) :=
        fun k => by rw [Polynomial.coeff_derivative, hcoeff_Q']; push_cast; ring
      have hc := congrArg (fun P : (ZMod p)[X] => P.coeff m) hQ_ode
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_zero] at hc
      have ht1 : (X * (1 - X) * Q.derivative.derivative).coeff m =
          (m : ZMod p) * ((m + 1 : ℕ) : ZMod p) * Q.coeff (m + 1) -
          (if m = 0 then 0 else ((m - 1 : ℕ) : ZMod p) * (m : ZMod p) * Q.coeff m) := by
        rw [show X * (1 - X) * Q.derivative.derivative =
            X * Q.derivative.derivative - X ^ 2 * Q.derivative.derivative by ring,
          Polynomial.coeff_sub, my_coeff_X_mul', Polynomial.coeff_X_pow_mul']
        cases m with
        | zero => simp
        | succ k =>
          cases k with
          | zero => simp [hcoeff_Q'']
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcoeff_Q'']
            have hle2 : 2 ≤ j + 2 := by omega
            simp only [hle2, ↓reduceIte, show j + 2 - 2 = j by omega, hcoeff_Q'']
      have ht2 : ((1 - 2 * X) * Q.derivative).coeff m =
          ((m + 1 : ℕ) : ZMod p) * Q.coeff (m + 1) - 2 * (m : ZMod p) * Q.coeff m := by
        rw [show (1 - 2 * X) * Q.derivative =
            Q.derivative - C (2 : ZMod p) * (X * Q.derivative) by rw [Polynomial.C_ofNat]; ring,
          Polynomial.coeff_sub, Polynomial.coeff_C_mul, my_coeff_X_mul', hcoeff_Q']
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcoeff_Q']
          push_cast; ring
      rw [ht1, ht2, ih (by omega)] at hc
      have hterm : ((m + 1 : ℕ) : ZMod p) ^ 2 * Q.coeff (m + 1) = 0 := by
        cases m with
        | zero => simp at hc ⊢; exact hc
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero, sub_zero] at hc
          push_cast at hc ⊢; linear_combination hc
      have hm1 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) hm
      exact (mul_eq_zero.mp hterm).resolve_left (pow_ne_zero 2 hm1)
  have hQ_zero : Q = 0 := by
    ext n
    by_cases hn : n < p
    · exact hQ_coeffs n hn
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact sub_eq_zero.mp hQ_zero

private lemma H_no_double_root (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Type} [Field K] [Algebra (ZMod p) K] (α : K)
    (h0 : Polynomial.aeval α (H p) = 0) (h1 : Polynomial.aeval α (H p).derivative = 0) :
    False := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hα0 : α ≠ 0 := by
    intro h; rw [h] at h0
    have : (H p).eval 0 = 1 := H_eval_zero p
    have : Polynomial.aeval (0 : K) (H p) = 1 := by
      rw [Polynomial.aeval_def, show (0 : K) = algebraMap (ZMod p) K 0 by simp,
        Polynomial.eval₂_at_apply, H_eval_zero, map_one]
    exact one_ne_zero (this.symm.trans h0)
  have hα1 : 1 - α ≠ 0 := by
    intro h
    have hα : α = 1 := (sub_eq_zero.mp h).symm
    rw [hα] at h0
    have hev : Polynomial.aeval (1 : K) (H p) = algebraMap (ZMod p) K ((-1 : ZMod p) ^ ((p - 1) / 2)) := by
      rw [Polynomial.aeval_def, show (1 : K) = algebraMap (ZMod p) K 1 by simp,
        Polynomial.eval₂_at_apply, H_eval_one p hp h5]
    rw [h0] at hev
    have hne : ((-1 : ZMod p) ^ ((p - 1) / 2)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact hne ((algebraMap (ZMod p) K).injective (by simpa using hev.symm))
  set HK : K[X] := (H p).map (algebraMap (ZMod p) K)
  set P : K[X] := HK.comp (X + C α)
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    simpa [HK, Polynomial.aeval_def, Polynomial.eval_map] using h0
  have hP1 : P.coeff 1 = 0 := by
    have hd : P.derivative = HK.derivative.comp (X + C α) := by
      rw [Polynomial.derivative_comp, show (X + C α : K[X]).derivative = 1 by simp, one_mul]
    have hc : P.coeff 1 = P.derivative.coeff 0 := by rw [Polynomial.coeff_derivative]; simp
    rw [hc, Polynomial.coeff_zero_eq_eval_zero, hd, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, Polynomial.derivative_map]
    simpa [HK, Polynomial.aeval_def, Polynomial.eval_map] using h1
  have hP_deg : P.natDegree ≤ (p - 1) / 2 := by
    calc P.natDegree ≤ HK.natDegree * (X + C α : K[X]).natDegree := Polynomial.natDegree_comp_le
      _ ≤ (H p).natDegree * 1 := Nat.mul_le_mul Polynomial.natDegree_map_le (my_natDegree_X_add_C_le α)
      _ = (p - 1) / 2 := by rw [mul_one, H_natDegree p hp h5]
  have hHK_ode : X * (1 - X) * HK.derivative.derivative + (1 - 2 * X) * HK.derivative -
      C (algebraMap (ZMod p) K (4 : ZMod p)⁻¹) * HK = 0 := by
    have := congrArg (Polynomial.map (algebraMap (ZMod p) K)) (pf_ode_H p hp h5)
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_C, Polynomial.map_zero, Polynomial.map_ofNat,
      ← Polynomial.derivative_map] at this
    exact this
  have hP_ode : (X + C α) * (1 - (X + C α)) * P.derivative.derivative +
      (1 - 2 * (X + C α)) * P.derivative -
      C (algebraMap (ZMod p) K (4 : ZMod p)⁻¹) * P = 0 := by
    have hd1 : P.derivative = HK.derivative.comp (X + C α) := by
      rw [Polynomial.derivative_comp, show (X + C α : K[X]).derivative = 1 by simp, one_mul]
    have hd2 : P.derivative.derivative = HK.derivative.derivative.comp (X + C α) := by
      rw [hd1, Polynomial.derivative_comp, show (X + C α : K[X]).derivative = 1 by simp, one_mul]
    have hc := congrArg (fun R : K[X] => R.comp (X + C α)) hHK_ode
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.C_comp, Polynomial.zero_comp,
      show (2 : K[X]).comp (X + C α) = 2 by simpa using Polynomial.C_comp (a := (2 : K)) (q := X + C α)] at hc
    rw [hd2, hd1]; exact hc
  have hP_coeffs : ∀ m : ℕ, m < p → P.coeff m = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact hP0
      | succ m1 =>
        cases m1 with
        | zero => exact hP1
        | succ k =>
          have hck := congrArg (fun R : K[X] => R.coeff k) hP_ode
          have hexp : (X + C α) * (1 - (X + C α)) * P.derivative.derivative +
              (1 - 2 * (X + C α)) * P.derivative -
              C (algebraMap (ZMod p) K (4 : ZMod p)⁻¹) * P =
              C (α * (1 - α)) * P.derivative.derivative +
              C (1 - 2 * α) * (X * P.derivative.derivative) -
              X ^ 2 * P.derivative.derivative +
              C (1 - 2 * α) * P.derivative -
              C (2 : K) * (X * P.derivative) -
              C (algebraMap (ZMod p) K (4 : ZMod p)⁻¹) * P := by
            simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          rw [hexp] at hck
          simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_zero] at hck
          have hkp1 : P.coeff (k + 1) = 0 := ih (k + 1) (by omega) (by omega)
          have hkp0 : P.coeff k = 0 := ih k (by omega) (by omega)
          have hPd0 : P.derivative.coeff k = 0 := by rw [Polynomial.coeff_derivative, hkp1]; simp
          have hPdd0 : (X * P.derivative.derivative).coeff k = 0 := by
            rw [my_coeff_X_mul']
            cases k with
            | zero => simp
            | succ j =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                Polynomial.coeff_derivative]
              rw [show j + 1 + 1 = j + 2 by omega, hkp1]; simp
          have hPdd2 : (X ^ 2 * P.derivative.derivative).coeff k = 0 := by
            rw [Polynomial.coeff_X_pow_mul']
            split_ifs with h2k
            · rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
                show k - 2 + 1 + 1 = k by omega, hkp0]; simp
            · rfl
          have hPd1 : (X * P.derivative).coeff k = 0 := by
            rw [my_coeff_X_mul']
            cases k with
            | zero => simp
            | succ j =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                Polynomial.coeff_derivative]
              rw [hkp0]; simp
          rw [hPdd0, hPdd2, hPd0, hPd1, hkp0] at hck
          simp only [mul_zero, add_zero, sub_zero] at hck
          rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hck
          have hcast_ne : ∀ j : ℕ, 0 < j → j < p → (j : K) ≠ 0 := fun j hj0 hjp => by
            have := natCast_ne_zero_of_lt hj0 hjp
            intro hjz
            exact this ((algebraMap (ZMod p) K).injective (by simpa using hjz))
          have h1ne : ((k + 1 : ℕ) : K) ≠ 0 := hcast_ne (k + 1) (by omega) (by omega)
          have h2ne : ((k + 2 : ℕ) : K) ≠ 0 := hcast_ne (k + 2) (by omega) hm
          have hfac : α * (1 - α) * ((k + 1 : ℕ) : K) * ((k + 2 : ℕ) : K) * P.coeff (k + 2) = 0 := by
            push_cast at hck ⊢; linear_combination hck
          rcases mul_eq_zero.mp hfac with hl | hres
          · rcases mul_eq_zero.mp hl with hl2 | h2z
            · rcases mul_eq_zero.mp hl2 with hl3 | h1z
              · exact absurd hl3 (mul_ne_zero hα0 hα1)
              · exact absurd h1z h1ne
            · exact absurd h2z h2ne
          · exact hres
  have hPzero : P = 0 := by
    ext m
    by_cases hm : m < p
    · exact hP_coeffs m hm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hHKzero : HK = 0 := by
    have := congrArg (fun R : K[X] => R.comp (X - C α)) hPzero
    simpa [P, Polynomial.comp_assoc] using this
  have hHzero : H p = 0 := Polynomial.map_injective _ (algebraMap (ZMod p) K).injective
    (by simpa [HK] using hHKzero)
  exact (H_monic p hp h5).ne_zero hHzero

private lemma H_isCoprime_deriv (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    IsCoprime (H p) (H p).derivative := by
  haveI : Fact p.Prime := ⟨hp⟩
  set g := EuclideanDomain.gcd (H p) (H p).derivative
  have hg_unit : IsUnit g := by
    by_contra hnu
    have hgnz : g ≠ 0 := by
      intro h0
      exact (H_monic p hp h5).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgnz
    haveI : Fact (Irreducible q) := ⟨hq_irr⟩
    let K := AdjoinRoot q
    let α : K := AdjoinRoot.root q
    have hqH : q ∣ H p := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_left _ _)
    have hqH' : q ∣ (H p).derivative := dvd_trans hq_dvd (EuclideanDomain.gcd_dvd_right _ _)
    have hα_q : Polynomial.aeval α q = 0 := AdjoinRoot.aeval_eq q ▸ AdjoinRoot.mk_self
    have h0 : Polynomial.aeval α (H p) = 0 := by
      rcases hqH with ⟨t, ht⟩; rw [ht, map_mul, hα_q, zero_mul]
    have h1 : Polynomial.aeval α (H p).derivative = 0 := by
      rcases hqH' with ⟨t, ht⟩; rw [ht, map_mul, hα_q, zero_mul]
    exact H_no_double_root p hp h5 α h0 h1
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (H p) (H p).derivative
  rcases hg_unit with ⟨u, hu⟩
  refine ⟨(↑u⁻¹ : (ZMod p)[X]) * EuclideanDomain.gcdA (H p) (H p).derivative,
          (↑u⁻¹ : (ZMod p)[X]) * EuclideanDomain.gcdB (H p) (H p).derivative, ?_⟩
  have h1 : (H p) * EuclideanDomain.gcdA (H p) (H p).derivative +
      (H p).derivative * EuclideanDomain.gcdB (H p) (H p).derivative = (u : (ZMod p)[X]) := by
    rw [hu]; exact hbez.symm
  calc (↑u⁻¹ : (ZMod p)[X]) * EuclideanDomain.gcdA (H p) (H p).derivative * H p +
        (↑u⁻¹ : (ZMod p)[X]) * EuclideanDomain.gcdB (H p) (H p).derivative * (H p).derivative
      = (↑u⁻¹ : (ZMod p)[X]) * ((H p) * EuclideanDomain.gcdA (H p) (H p).derivative +
          (H p).derivative * EuclideanDomain.gcdB (H p) (H p).derivative) := by ring
    _ = (↑u⁻¹ : (ZMod p)[X]) * (u : (ZMod p)[X]) := by rw [h1]
    _ = 1 := by simp

private lemma H_squarefree (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : Squarefree (H p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := H_isCoprime_deriv p hp h5
  intro x hx
  rcases hx with ⟨y, hy⟩
  have hxH : x ∣ H p := ⟨x * y, by rw [hy]; ring⟩
  have hxH' : x ∣ (H p).derivative := by
    rw [hy, Polynomial.derivative_mul, Polynomial.derivative_mul]
    exact ⟨x.derivative * y + x.derivative * y + x * y.derivative, by ring⟩
  have hx1 : x ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hxH u) (dvd_mul_of_dvd_right hxH' v)
  exact isUnit_of_dvd_one hx1

/-! ### Part 7, 8, 9, 10: `AB` reduction, Riccati identity, `B` basic & simplicity -/

private lemma derivative_Fpow_eq_zero (p : ℕ) (hp : p.Prime) :
    PowerSeries.derivative (ZMod p) (Fpow p) = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, Fpow, PowerSeries.coeff_mk, map_zero]
  split_ifs with hd
  · rcases hd with ⟨m, hm⟩
    have hz : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (n + 1) p).mpr ⟨m, hm⟩
    have : ((n : ZMod p) + 1) = 0 := by simpa [Nat.cast_add, Nat.cast_one] using hz
    rw [this, mul_zero]
  · simp

private lemma AB_reduction (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    A p = (B p : PowerSeries (ZMod p)) * Fpow p := by
  unfold A Dps
  rw [dwork_mod_p p hp h5]
  rw [Derivation.leibniz, derivative_Fpow_eq_zero p hp, smul_zero, zero_add,
    PowerSeries.derivative_coe]
  unfold B
  rw [show (2 : (ZMod p)[X]) = 1 + 1 by norm_num,
    show (6 : (ZMod p)[X]) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X,
    Polynomial.coe_one, smul_eq_mul]
  ring

private lemma riccati_poly (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    6 * X * (1 - X) * ((B p).derivative * H p - B p * (H p).derivative) =
      -(B p) ^ 2 + 2 * (1 - 2 * X) * B p * H p - Lpoly p * (H p) ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h4 := four_ne_zero p hp h5
  have hpf := pf_ode_H p hp h5
  have hBd : (B p).derivative =
      -2 * H p + 7 * (1 - 2 * X) * (H p).derivative +
      6 * X * (1 - X) * (H p).derivative.derivative := by
    unfold B
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_ofNat]
    ring
  have h4inv : (6 : (ZMod p)[X]) * C ((4 : ZMod p)⁻¹) = C ((3 : ZMod p) * (2 : ZMod p)⁻¹) := by
    rw [← Polynomial.C_ofNat (n := 6), ← map_mul]
    congr 1
    have h2 := two_ne_zero p hp h5
    field_simp [h2, h4]; norm_num
  have hB'step : 6 * X * (1 - X) * (B p).derivative =
      -3 * X * (1 - X) * H p + (1 - 2 * X) * (6 * X * (1 - X) * (H p).derivative) := by
    have h1 := congrArg (fun P : (ZMod p)[X] => 6 * P) hpf
    simp only [mul_zero] at h1
    have h1' : 6 * X * (1 - X) * (H p).derivative.derivative =
        -6 * (1 - 2 * X) * (H p).derivative + C ((3 : ZMod p) * (2 : ZMod p)⁻¹) * H p := by
      have : 6 * (C ((4 : ZMod p)⁻¹) * H p) = C ((3 : ZMod p) * (2 : ZMod p)⁻¹) * H p := by
        rw [← mul_assoc, h4inv]
      linear_combination h1 + this
    rw [hBd]
    have hhalf : (6 : (ZMod p)[X]) * C ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 12 = -3 := by
      rw [← Polynomial.C_ofNat (n := 6), ← map_mul,
        ← Polynomial.C_ofNat (n := 12), ← map_sub,
        show (-3 : (ZMod p)[X]) = C (-3 : ZMod p) by rw [map_neg, Polynomial.C_ofNat]]
      congr 1
      have h2 := two_ne_zero p hp h5
      field_simp [h2]; norm_num
    linear_combination 6 * X * (1 - X) * h1' + X * (1 - X) * H p * hhalf
  rw [show 6 * X * (1 - X) * ((B p).derivative * H p - B p * (H p).derivative) =
      (6 * X * (1 - X) * (B p).derivative) * H p -
      B p * (6 * X * (1 - X) * (H p).derivative) by ring, hB'step]
  unfold B Lpoly
  ring

private lemma B_monic_and_natDegree (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (B p).Monic ∧ (B p).natDegree = (p + 1) / 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  set r := (p - 1) / 2
  have hrp : 2 * r + 1 = p := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  have hdeg_eq : (p + 1) / 2 = r + 1 := by omega
  have hdeg_le : (B p).natDegree ≤ r + 1 := by
    unfold B
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · calc ((1 - 2 * X) * H p).natDegree
          ≤ (1 - 2 * X : (ZMod p)[X]).natDegree + (H p).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + r := Nat.add_le_add (by
            rw [show (1 - 2 * X : (ZMod p)[X]) = C 1 + C (-2) * X by
              rw [map_one, map_neg, Polynomial.C_ofNat]; ring]
            exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (by
                haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
                rw [Polynomial.natDegree_X])))) (le_of_eq (H_natDegree p hp h5))
        _ = r + 1 := add_comm _ _
    · calc (6 * X * (1 - X) * (H p).derivative).natDegree
          ≤ (6 * X * (1 - X) : (ZMod p)[X]).natDegree + (H p).derivative.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 2 + (r - 1) := Nat.add_le_add (by
            rw [show (6 * X * (1 - X) : (ZMod p)[X]) = C 6 * X + C (-6) * X ^ 2 by
              rw [Polynomial.C_ofNat, map_neg, Polynomial.C_ofNat]; ring]
            haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X]; decide)
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]))
            (le_trans (Polynomial.natDegree_derivative_le _) (by rw [H_natDegree p hp h5]))
        _ ≤ r + 1 := by omega
  have hlead : (B p).coeff (r + 1) = 1 := by
    unfold B
    rw [show (1 - 2 * X) * H p + 6 * X * (1 - X) * (H p).derivative =
        H p - C (2 : ZMod p) * (X * H p) + C (6 : ZMod p) * (X * (H p).derivative) -
        C (6 : ZMod p) * (X ^ 2 * (H p).derivative) by
          rw [Polynomial.C_ofNat, Polynomial.C_ofNat]; ring]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
    have h2_le : 2 ≤ r + 1 := by omega
    simp only [h2_le, ↓reduceIte, show r + 1 - 2 = r - 1 by omega,
      Polynomial.coeff_derivative, show r - 1 + 1 = r by omega]
    rw [H_coeff, H_coeff, Nat.choose_eq_zero_of_lt (by omega : r < r + 1), Nat.choose_self]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_sub, Nat.cast_one, one_pow, mul_one]
    have hrc : ((r - 1 : ℕ) : ZMod p) + 1 = (r : ZMod p) := by
      have := congrArg (fun m : ℕ => (m : ZMod p)) (show r - 1 + 1 = r by omega)
      simpa [Nat.cast_add, Nat.cast_one] using this
    rw [hrc]
    have hr_val := congrArg (fun m : ℕ => (m : ZMod p)) hrp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at hr_val
    linear_combination -3 * hr_val
  have hdeg : (B p).natDegree = r + 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  refine ⟨?_, by rw [hdeg, hdeg_eq]⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hlead]

private lemma B_isCoprime_H (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    IsCoprime (B p) (H p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hX : IsCoprime (X : (ZMod p)[X]) (H p) := by
    have h0 : ¬ IsRoot (H p) 0 := by rw [IsRoot, H_eval_zero]; exact one_ne_zero
    have hnd : ¬ (X : (ZMod p)[X]) ∣ H p := by
      rw [show (X : (ZMod p)[X]) = X - C 0 by simp, Polynomial.dvd_iff_isRoot]; exact h0
    exact (Polynomial.prime_X.coprime_iff_not_dvd).mpr hnd
  have h1X : IsCoprime (1 - X : (ZMod p)[X]) (H p) := by
    have h1 : ¬ IsRoot (H p) 1 := by
      rw [IsRoot, H_eval_one p hp h5]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hnd : ¬ (X - C (1 : ZMod p)) ∣ H p := by rwa [Polynomial.dvd_iff_isRoot]
    have hpr : Prime (X - C (1 : ZMod p)) := Polynomial.prime_X_sub_C 1
    have hcop := (hpr.coprime_iff_not_dvd).mpr hnd
    have hassoc : (1 - X : (ZMod p)[X]) = -(X - C 1) := by simp
    rw [hassoc]; exact hcop.neg_left
  have h6 : IsCoprime (C (6 : ZMod p)) (H p) :=
    ⟨C ((6 : ZMod p)⁻¹), 0, by rw [← map_mul, inv_mul_cancel₀ (six_ne_zero p hp h5), map_one, zero_mul, add_zero]⟩
  have h6h : IsCoprime (6 * X * (1 - X) : (ZMod p)[X]) (H p) := by
    rw [← Polynomial.C_ofNat (n := 6)]
    exact (h6.mul_left hX).mul_left h1X
  have hprod : IsCoprime (6 * X * (1 - X) * (H p).derivative) (H p) :=
    h6h.mul_left (H_isCoprime_deriv p hp h5).symm
  obtain ⟨u, v, huv⟩ := hprod
  refine ⟨u, v - u * (1 - 2 * X), ?_⟩
  unfold B
  linear_combination huv

private lemma B_simple (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (K : Type) [Field K] [Algebra (ZMod p) K] (α : K)
    (hB0 : Polynomial.aeval α (B p) = 0)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hL : Polynomial.aeval α (Lpoly p) ≠ 0) :
    Polynomial.aeval α (B p).derivative ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hHne : Polynomial.aeval α (H p) ≠ 0 := by
    intro hH0
    obtain ⟨u, v, huv⟩ := B_isCoprime_H p hp h5
    have := congrArg (Polynomial.aeval α) huv
    simp [hB0, hH0] at this
  have hric := congrArg (Polynomial.aeval α) (riccati_poly p hp h5)
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
    Polynomial.aeval_X, hB0, mul_zero, zero_mul, sub_zero, zero_add, neg_zero] at hric
  intro hBd0
  rw [hBd0] at hric; simp only [mul_zero, zero_mul, zero_sub] at hric
  exact mul_ne_zero hL (pow_ne_zero 2 hHne) (by linear_combination hric)

/-! ### Part 11: Elliptic points `L` (`j = 0`) and `M` (`j = 1728`) -/

private lemma H_rev_aeval (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Type} [Field K] [Algebra (ZMod p) K] (α : K) (hα : α ≠ 0) :
    α ^ ((p - 1) / 2) * Polynomial.aeval α⁻¹ (H p) = Polynomial.aeval α (H p) := by
  set r := (p - 1) / 2
  have hsum : ∀ x : K, Polynomial.aeval x (H p) =
      ∑ k ∈ Finset.range (r + 1),
        algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * x ^ k := fun x => by
    unfold H
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rfl
  rw [hsum α⁻¹, hsum α, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ r := by omega
  have hsub : r + 1 - 1 - k = r - k := by omega
  rw [hsub, Nat.choose_symm hle]
  have hpow : α ^ r * α⁻¹ ^ (r - k) = α ^ k := by
    rw [inv_pow, show α ^ r = α ^ (r - k) * α ^ k by rw [← pow_add]; congr 1; omega]
    have hne : α ^ (r - k) ≠ 0 := pow_ne_zero _ hα
    field_simp [hne]
  calc α ^ r * (algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * α⁻¹ ^ (r - k))
      = algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * (α ^ r * α⁻¹ ^ (r - k)) := by ring
    _ = algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * α ^ k := by rw [hpow]

private lemma H_rev_deriv_aeval (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Type} [Field K] [Algebra (ZMod p) K] (α : K) (hα : α ≠ 0) :
    Polynomial.aeval α (H p).derivative =
      (((p - 1) / 2 : ℕ) : K) * α ^ ((p - 1) / 2 - 1) * Polynomial.aeval α⁻¹ (H p) -
      α ^ ((p - 1) / 2 - 2) * Polynomial.aeval α⁻¹ (H p).derivative := by
  set r := (p - 1) / 2
  have hr2 : 2 ≤ r := by omega
  have hsum : ∀ x : K, Polynomial.aeval x (H p) =
      ∑ k ∈ Finset.range (r + 1),
        algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * x ^ k := fun x => by
    unfold H
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rfl
  have hsum' : ∀ x : K, Polynomial.aeval x (H p).derivative =
      ∑ k ∈ Finset.range (r + 1),
        algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2)) * ((k : K) * x ^ (k - 1)) := fun x => by
    unfold H
    rw [Polynomial.derivative_sum]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, map_natCast]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum' α, hsum α⁻¹, hsum' α⁻¹, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ r := by omega
  have hsub : r + 1 - 1 - k = r - k := by omega
  rw [hsub, Nat.choose_symm hle]
  set c := algebraMap (ZMod p) K ((((r.choose k : ℕ) : ZMod p) ^ 2))
  suffices h : ((r - k : ℕ) : K) * α ^ (r - k - 1) =
      (r : K) * α ^ (r - 1) * α⁻¹ ^ k -
      α ^ (r - 2) * ((k : K) * α⁻¹ ^ (k - 1)) by
    linear_combination c * h
  rw [Nat.cast_sub hle]
  cases k with
  | zero => simp
  | succ k1 =>
    by_cases hkr : k1 + 1 = r
    · rw [hkr, Nat.sub_self, sub_self, zero_mul]
      have h1 : α ^ (r - 1) * α⁻¹ ^ r = α⁻¹ := by
        rw [inv_pow, show α ^ r = α ^ (r - 1) * α by rw [← pow_succ]; congr 1; omega]
        field_simp [pow_ne_zero (r - 1) hα, hα]
      have h2 : α ^ (r - 2) * α⁻¹ ^ (r - 1) = α⁻¹ := by
        rw [inv_pow, show α ^ (r - 1) = α ^ (r - 2) * α by rw [← pow_succ]; congr 1; omega]
        field_simp [pow_ne_zero (r - 2) hα, hα]
      rw [mul_assoc, h1,
        show α ^ (r - 2) * ((r : K) * α⁻¹ ^ (r - 1)) = (r : K) * (α ^ (r - 2) * α⁻¹ ^ (r - 1)) by ring,
        h2, sub_self]
    · have hlt : k1 + 1 < r := by omega
      have h1 : α ^ (r - 1) * α⁻¹ ^ (k1 + 1) = α ^ (r - (k1 + 1) - 1) := by
        rw [inv_pow, show α ^ (r - 1) = α ^ (k1 + 1) * α ^ (r - (k1 + 1) - 1) by
          rw [← pow_add]; congr 1; omega]
        field_simp [pow_ne_zero _ hα]
      have h2 : α ^ (r - 2) * α⁻¹ ^ k1 = α ^ (r - (k1 + 1) - 1) := by
        rw [inv_pow, show α ^ (r - 2) = α ^ k1 * α ^ (r - (k1 + 1) - 1) by
          rw [← pow_add]; congr 1; omega]
        field_simp [pow_ne_zero _ hα]
      rw [Nat.add_sub_cancel, mul_assoc, h1,
        show α ^ (r - 2) * (((k1 + 1 : ℕ) : K) * α⁻¹ ^ k1) =
          ((k1 + 1 : ℕ) : K) * (α ^ (r - 2) * α⁻¹ ^ k1) by ring, h2]
      ring

private lemma H_comp_one_sub_deriv_aeval (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Type} [Field K] [Algebra (ZMod p) K] (α : K) :
    -Polynomial.aeval (1 - α) (H p).derivative =
      algebraMap (ZMod p) K ((-1 : ZMod p) ^ ((p - 1) / 2)) * Polynomial.aeval α (H p).derivative := by
  have hd := congrArg Polynomial.derivative (H_comp_one_sub p hp h5)
  rw [Polynomial.derivative_comp, show (1 - X : (ZMod p)[X]).derivative = -1 by simp,
    Polynomial.derivative_C_mul] at hd
  have hev := congrArg (Polynomial.aeval α) hd
  simpa [map_mul, map_neg, map_one, Polynomial.aeval_comp] using hev

private lemma dvd_of_map_dvd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hinj : Function.Injective φ) {P Q : R[X]} (hQ : Q.Monic) (hd : Q.map φ ∣ P.map φ) :
    Q ∣ P := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ]
  apply Polynomial.map_injective φ hinj
  rw [Polynomial.map_zero, Polynomial.map_modByMonic φ hQ]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQ.map φ)).mpr hd

private lemma Lpoly_monic (p : ℕ) (hp : p.Prime) : (Lpoly p).Monic := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold Lpoly
  rw [show (X ^ 2 - X + 1 : (ZMod p)[X]) = X ^ 2 + (-X + 1) by ring]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.degree_neg, Polynomial.degree_X]; norm_num
  · rw [Polynomial.degree_one]; norm_num

private lemma Lpoly_root_props (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    {K : Type} [Field K] [Algebra (ZMod p) K] {α : K}
    (hα : Polynomial.aeval α (Lpoly p) = 0) :
    α ^ 2 - α + 1 = 0 ∧ α * (1 - α) = 1 ∧ 1 - α = α⁻¹ ∧ α ^ 3 = -1 ∧
    α ≠ 0 ∧ α ≠ 1 ∧ 1 - 2 * α ≠ 0 ∧ 2 * α - 1 ≠ 0 ∧
    (1 - 2 * α) ^ 2 = -3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hsq : α ^ 2 - α + 1 = 0 := by
    simpa [Lpoly, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] using hα
  have hprod : α * (1 - α) = 1 := by linear_combination -hsq
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  have hα1 : α ≠ 1 := fun h => by rw [h, sub_self, mul_zero] at hprod; exact zero_ne_one hprod
  have hinv : 1 - α = α⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hcube : α ^ 3 = -1 := by linear_combination (α + 1) * hsq
  have h3ne : (3 : K) ≠ 0 := by
    intro h3
    exact three_ne_zero p hp h5 ((algebraMap (ZMod p) K).injective (by rw [map_ofNat, map_zero]; exact h3))
  have h12sq : (1 - 2 * α) ^ 2 = -3 := by linear_combination 4 * hsq
  have h12ne : 1 - 2 * α ≠ 0 := fun h => by
    rw [h, zero_pow (by omega : 2 ≠ 0)] at h12sq
    exact h3ne (neg_eq_zero.mp h12sq.symm)
  have h21ne : 2 * α - 1 ≠ 0 := fun h => h12ne (by linear_combination -h)
  exact ⟨hsq, hprod, hinv, hcube, hα0, hα1, h12ne, h21ne, h12sq⟩

private lemma L_cases (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p % 3 = 2 → Lpoly p ∣ H p) ∧
    (p % 3 = 1 → Lpoly p ^ 2 ∣ B p ∧ ¬ Lpoly p ^ 3 ∣ B p ∧ IsCoprime (Lpoly p) (H p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let φ : ZMod p →+* K := algebraMap (ZMod p) K
  haveI : CharP K p := charP_of_injective_algebraMap φ.injective p
  have hLmon : (Lpoly p).Monic := Lpoly_monic p hp
  have hLdeg : ((Lpoly p).map φ).degree = 2 := by
    rw [Polynomial.degree_map_eq_of_injective φ.injective, Lpoly,
      show (X ^ 2 - X + 1 : (ZMod p)[X]) = X ^ 2 + (-X + 1) by ring,
      Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 2
    · rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg, Polynomial.degree_X]; norm_num
      · rw [Polynomial.degree_one]; norm_num
  have hLne : ((Lpoly p).map φ).degree ≠ 0 := by rw [hLdeg]; norm_num
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root ((Lpoly p).map φ) hLne
  have hα : Polynomial.aeval α (Lpoly p) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hα_root
  obtain ⟨hsq, hprod, hinv, hcube, hα0, hα1, h12ne, h21ne, h12sq⟩ := Lpoly_root_props p hp h5 hα
  have hLfac : (Lpoly p).map φ = (X - C α) * (X - C (1 - α)) := by
    rw [Lpoly]; simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
    have hmul : C α * C (1 - α) = (1 : K[X]) := by rw [← map_mul, hprod, map_one]
    have hsum : C α + C (1 - α) = (1 : K[X]) := by rw [← map_add]; simp
    linear_combination X * hsum - hmul
  have hne_roots : α ≠ 1 - α := fun h => h12ne (by linear_combination -h)
  have hcop_lin : IsCoprime (X - C α : K[X]) (X - C (1 - α)) := by
    refine ⟨C ((1 - 2 * α)⁻¹), -C ((1 - 2 * α)⁻¹), ?_⟩
    rw [show C ((1 - 2 * α)⁻¹) * (X - C α) + -C ((1 - 2 * α)⁻¹) * (X - C (1 - α)) =
        C ((1 - 2 * α)⁻¹ * ((1 - α) - α)) by simp only [map_mul, map_sub]; ring]
    rw [show (1 - α) - α = 1 - 2 * α by ring, inv_mul_cancel₀ h12ne, map_one]
  set r := (p - 1) / 2
  have hβ_sym : ∀ β : K, Polynomial.aeval β (Lpoly p) = 0 →
      ((-β) ^ r - 1) * Polynomial.aeval β (H p) = 0 := fun β hβ => by
    obtain ⟨_, _, hβinv, _, hβ0, _, _, _, _⟩ := Lpoly_root_props p hp h5 hβ
    have h1 : Polynomial.aeval (1 - β) (H p) =
        φ ((-1 : ZMod p) ^ r) * Polynomial.aeval β (H p) := by
      have hc := congrArg (Polynomial.aeval β) (H_comp_one_sub p hp h5)
      simpa [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, φ] using hc
    have h2 : β ^ r * Polynomial.aeval β⁻¹ (H p) = Polynomial.aeval β (H p) :=
      H_rev_aeval p hp h5 β hβ0
    rw [hβinv] at h1
    rw [h1] at h2
    have hneg : β ^ r * φ ((-1 : ZMod p) ^ r) = (-β) ^ r := by
      rw [map_pow, map_neg, map_one, ← mul_pow]; ring
    rw [← mul_assoc, hneg] at h2
    linear_combination h2
  have hβ_eq : Polynomial.aeval (1 - α) (Lpoly p) = 0 := by
    simp only [Lpoly, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X]
    linear_combination hsq
  constructor
  · intro hp3
    have hroot_H : ∀ β : K, Polynomial.aeval β (Lpoly p) = 0 → Polynomial.aeval β (H p) = 0 := by
      intro β hβ
      obtain ⟨_, _, _, hβcube, _, _, _, _, _⟩ := Lpoly_root_props p hp h5 hβ
      have hnb_cube : (-β) ^ 3 = 1 := by rw [neg_pow, show (-1 : K) ^ 3 = -1 by norm_num, hβcube]; norm_num
      have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hrmod : r = 3 * (p / 6) + 2 := by omega
      have hpow : (-β) ^ r = (-β) ^ 2 := by
        rw [hrmod, pow_add, pow_mul, hnb_cube, one_pow, one_mul]
      have hne1 : (-β) ^ 2 - 1 ≠ 0 := by
        intro h0
        have hsq1 : (-β) ^ 2 = 1 := sub_eq_zero.mp h0
        have hnb1 : -β = 1 := by
          calc -β = (-β) * (-β) ^ 2 := by rw [hsq1, mul_one]
            _ = (-β) ^ 3 := by ring
            _ = 1 := hnb_cube
        have hβm1 : β = -1 := by linear_combination -hnb1
        rw [hβm1] at hβ
        have h3z : (3 : K) = 0 := by
          have : Polynomial.aeval (-1 : K) (Lpoly p) = 3 := by
            simp only [Lpoly, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X]; norm_num
          exact this.symm.trans hβ
        exact three_ne_zero p hp h5 (φ.injective (by rw [map_ofNat, map_zero]; exact h3z))
      have hs := hβ_sym β hβ
      rw [hpow] at hs
      exact (mul_eq_zero.mp hs).resolve_left hne1
    have hd1 : (X - C α : K[X]) ∣ (H p).map φ :=
      Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot_H α hα)
    have hd2 : (X - C (1 - α) : K[X]) ∣ (H p).map φ :=
      Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot_H (1 - α) hβ_eq)
    exact dvd_of_map_dvd φ φ.injective hLmon (hLfac ▸ hcop_lin.mul_dvd hd1 hd2)
  · intro hp3
    have h6ne : (6 : K) ≠ 0 := fun h => six_ne_zero p hp h5 (φ.injective (by rw [map_ofNat, map_zero]; exact h))
    have h2ne : (2 : K) ≠ 0 := fun h => two_ne_zero p hp h5 (φ.injective (by rw [map_ofNat, map_zero]; exact h))
    have hroot_B : ∀ β : K, Polynomial.aeval β (Lpoly p) = 0 →
        Polynomial.aeval β (B p) = 0 ∧ Polynomial.aeval β (B p).derivative = 0 := by
      intro β hβ
      obtain ⟨_, hβprod, hβinv, hβcube, hβ0, hβ1, hβ12ne, _, hβ12sq⟩ := Lpoly_root_props p hp h5 hβ
      have hnb_cube : (-β) ^ 3 = 1 := by rw [neg_pow, show (-1 : K) ^ 3 = -1 by norm_num, hβcube]; norm_num
      have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hrmod : r = 3 * (p / 6) := by omega
      have hnb_r : (-β) ^ r = 1 := by rw [hrmod, pow_mul, hnb_cube, one_pow]
      have h1 : Polynomial.aeval β⁻¹ (H p) = φ ((-1 : ZMod p) ^ r) * Polynomial.aeval β (H p) := by
        rw [← hβinv]
        have hc := congrArg (Polynomial.aeval β) (H_comp_one_sub p hp h5)
        simpa [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, φ] using hc
      have h1' : Polynomial.aeval β⁻¹ (H p).derivative =
          -φ ((-1 : ZMod p) ^ r) * Polynomial.aeval β (H p).derivative := by
        rw [← hβinv]
        have hc := H_comp_one_sub_deriv_aeval p hp h5 β
        linear_combination -hc
      have hrev := H_rev_deriv_aeval p hp h5 β hβ0
      rw [h1, h1'] at hrev
      have hsign : β ^ r * φ ((-1 : ZMod p) ^ r) = 1 := by
        rw [map_pow, map_neg, map_one, ← mul_pow, show β * -1 = -β by ring, hnb_r]
      have hrm1 : β ^ (r - 1) * φ ((-1 : ZMod p) ^ r) = β⁻¹ := by
        have hr1 : β ^ r = β ^ (r - 1) * β := by rw [← pow_succ]; congr 1; omega
        apply mul_left_cancel₀ hβ0
        calc β * (β ^ (r - 1) * φ ((-1 : ZMod p) ^ r))
            = (β ^ (r - 1) * β) * φ ((-1 : ZMod p) ^ r) := by ring
          _ = β ^ r * φ ((-1 : ZMod p) ^ r) := by rw [hr1]
          _ = 1 := hsign
          _ = β * β⁻¹ := (mul_inv_cancel₀ hβ0).symm
      have hrm2 : β ^ (r - 2) * φ ((-1 : ZMod p) ^ r) = β⁻¹ ^ 2 := by
        have hr2 : β ^ r = β ^ (r - 2) * β ^ 2 := by rw [← pow_add]; congr 1; omega
        apply mul_left_cancel₀ (pow_ne_zero 2 hβ0)
        calc β ^ 2 * (β ^ (r - 2) * φ ((-1 : ZMod p) ^ r))
            = (β ^ (r - 2) * β ^ 2) * φ ((-1 : ZMod p) ^ r) := by ring
          _ = β ^ r * φ ((-1 : ZMod p) ^ r) := by rw [hr2]
          _ = 1 := hsign
          _ = β ^ 2 * β⁻¹ ^ 2 := by rw [← mul_pow, mul_inv_cancel₀ hβ0, one_pow]
      have hrev' : Polynomial.aeval β (H p).derivative =
          (r : K) * β⁻¹ * Polynomial.aeval β (H p) +
          β⁻¹ ^ 2 * Polynomial.aeval β (H p).derivative := by
        rw [show (r : K) * β ^ (r - 1) * (φ ((-1 : ZMod p) ^ r) * Polynomial.aeval β (H p)) =
            (r : K) * (β ^ (r - 1) * φ ((-1 : ZMod p) ^ r)) * Polynomial.aeval β (H p) by ring,
          show β ^ (r - 2) * (-φ ((-1 : ZMod p) ^ r) * Polynomial.aeval β (H p).derivative) =
            -(β ^ (r - 2) * φ ((-1 : ZMod p) ^ r)) * Polynomial.aeval β (H p).derivative by ring,
          hrm1, hrm2] at hrev
        linear_combination hrev
      have hH'_rel : (1 - 2 * β) * Polynomial.aeval β (H p).derivative =
          -(r : K) * Polynomial.aeval β (H p) := by
        have hmul := congrArg (β * ·) hrev'
        have hbb : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
        have hbb2 : β * β⁻¹ ^ 2 = β⁻¹ := by rw [sq, ← mul_assoc, hbb, one_mul]
        rw [mul_add, ← mul_assoc, show β * ((r : K) * β⁻¹) = (r : K) * (β * β⁻¹) by ring,
          hbb, mul_one, ← mul_assoc, hbb2, ← hβinv] at hmul
        linear_combination -hmul
      have hrK : 2 * (r : K) = -1 := by
        have hrc := congrArg φ (r_cast_eq p hp h5)
        simp only [map_natCast, map_neg, map_inv₀, map_ofNat] at hrc
        rw [hrc, mul_neg, mul_inv_cancel₀ h2ne]
      have hBval : (1 - 2 * β) * Polynomial.aeval β (B p) = 0 := by
        have hBdef : Polynomial.aeval β (B p) =
            (1 - 2 * β) * Polynomial.aeval β (H p) + 6 * Polynomial.aeval β (H p).derivative := by
          unfold B
          simp only [map_add, map_mul, map_sub, map_one, map_ofNat, Polynomial.aeval_X]
          linear_combination 6 * Polynomial.aeval β (H p).derivative * hβprod
        rw [hBdef]
        linear_combination Polynomial.aeval β (H p) * hβ12sq + 6 * hH'_rel - 3 * Polynomial.aeval β (H p) * hrK
      have hB0 : Polynomial.aeval β (B p) = 0 := (mul_eq_zero.mp hBval).resolve_left hβ12ne
      have hHne : Polynomial.aeval β (H p) ≠ 0 := by
        intro hH0
        obtain ⟨u, v, huv⟩ := B_isCoprime_H p hp h5
        have := congrArg (Polynomial.aeval β) huv
        simp [hB0, hH0] at this
      have hric := congrArg (Polynomial.aeval β) (riccati_poly p hp h5)
      simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
        Polynomial.aeval_X, hB0, hβ, mul_zero, zero_mul, sub_zero, zero_add, neg_zero] at hric
      have hB'0 : Polynomial.aeval β (B p).derivative = 0 := by
        have : 6 * Polynomial.aeval β (B p).derivative * Polynomial.aeval β (H p) = 0 := by
          linear_combination hric - 6 * Polynomial.aeval β (B p).derivative * Polynomial.aeval β (H p) * hβprod
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hHne)).resolve_left h6ne
      exact ⟨hB0, hB'0⟩
    have hsq_dvd : ∀ β : K, Polynomial.aeval β (B p) = 0 → Polynomial.aeval β (B p).derivative = 0 →
        (X - C β : K[X]) ^ 2 ∣ (B p).map φ := fun β h0 h1 => by
      have hd1 : (X - C β : K[X]) ∣ (B p).map φ :=
        Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h0)
      rcases hd1 with ⟨Q, hQ⟩
      have hQ0 : Q.eval β = 0 := by
        have hd := congrArg Polynomial.derivative hQ
        rw [Polynomial.derivative_mul, show (X - C β : K[X]).derivative = 1 by simp, one_mul,
          Polynomial.derivative_map] at hd
        have hev := congrArg (Polynomial.eval β) hd
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
        have h1' : ((B p).derivative.map φ).eval β = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using h1
        exact hev.symm.trans h1'
      rcases Polynomial.dvd_iff_isRoot.mpr hQ0 with ⟨R, hR⟩
      exact ⟨R, by rw [hQ, hR]; ring⟩
    obtain ⟨hBα, hB'α⟩ := hroot_B α hα
    obtain ⟨hBβ, hB'β⟩ := hroot_B (1 - α) hβ_eq
    have hL2_dvd : Lpoly p ^ 2 ∣ B p := by
      refine dvd_of_map_dvd φ φ.injective (hLmon.pow 2) ?_
      rw [Polynomial.map_pow, hLfac, mul_pow]
      exact (hcop_lin.pow_left.pow_right).mul_dvd (hsq_dvd α hBα hB'α) (hsq_dvd (1 - α) hBβ hB'β)
    have hL3_ndvd : ¬ Lpoly p ^ 3 ∣ B p := by
      intro hd3
      have hHne : Polynomial.aeval α (H p) ≠ 0 := by
        intro hH0
        obtain ⟨u, v, huv⟩ := B_isCoprime_H p hp h5
        have := congrArg (Polynomial.aeval α) huv
        simp [hBα, hH0] at this
      have hricd := congrArg (fun P : (ZMod p)[X] => Polynomial.aeval α P.derivative) (riccati_poly p hp h5)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_neg, Polynomial.derivative_pow, Polynomial.derivative_one,
        Polynomial.derivative_X, Polynomial.derivative_ofNat,
        map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
        Polynomial.aeval_X, hBα, hB'α, hα, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        neg_zero, zero_sub] at hricd
      have hL' : Polynomial.aeval α (Lpoly p).derivative = 2 * α - 1 := by
        unfold Lpoly
        simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
          Polynomial.derivative_X, Polynomial.derivative_one, map_add, map_sub, map_mul, map_pow,
          Polynomial.aeval_C, map_one, map_ofNat, map_natCast, Polynomial.aeval_X, Nat.cast_ofNat,
          pow_one, mul_one, add_zero]
        ring
      rw [hL'] at hricd
      have hB''_ne : Polynomial.aeval α (B p).derivative.derivative ≠ 0 := by
        intro hz
        rw [hz] at hricd; simp only [mul_zero, zero_mul] at hricd
        exact mul_ne_zero h21ne (pow_ne_zero 2 hHne) (by linear_combination hricd)
      have hmap3 : ((X - C α : K[X]) ^ 3) ∣ (B p).map φ := by
        have hm := Polynomial.map_dvd φ hd3
        rw [Polynomial.map_pow, hLfac, mul_pow] at hm
        exact dvd_trans (dvd_mul_right _ _) hm
      rcases hmap3 with ⟨Q, hQ⟩
      have hd1 := congrArg Polynomial.derivative hQ
      have hd2 := congrArg Polynomial.derivative hd1
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow,
        show (X - C α : K[X]).derivative = 1 by simp,
        Polynomial.derivative_add, Polynomial.derivative_ofNat,
        ← Polynomial.derivative_map] at hd2
      have hev := congrArg (Polynomial.eval α) hd2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0),
        mul_zero, zero_mul, add_zero] at hev
      have hz' : Polynomial.aeval α (B p).derivative.derivative = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hev
      exact hB''_ne hz'
    have hLcop : IsCoprime (Lpoly p) (H p) := by
      have hLd : Lpoly p ∣ B p := dvd_trans (dvd_pow_self _ (by omega : 2 ≠ 0)) hL2_dvd
      rcases hLd with ⟨Q, hQ⟩
      obtain ⟨u, v, huv⟩ := B_isCoprime_H p hp h5
      exact ⟨u * Q, v, by rw [← huv, hQ]; ring⟩
    exact ⟨hL2_dvd, hL3_ndvd, hLcop⟩

private lemma B_comp_one_sub (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (B p).comp (1 - X) = -C ((-1 : ZMod p) ^ ((p - 1) / 2)) * B p := by
  have hd : (H p).derivative.comp (1 - X) = -C ((-1 : ZMod p) ^ ((p - 1) / 2)) * (H p).derivative := by
    have h := congrArg Polynomial.derivative (H_comp_one_sub p hp h5)
    rw [Polynomial.derivative_comp, show (1 - X : (ZMod p)[X]).derivative = -1 by simp,
      Polynomial.derivative_C_mul] at h
    linear_combination -h
  unfold B
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp,
    show (2 : (ZMod p)[X]).comp (1 - X) = 2 by simpa using Polynomial.C_comp (a := (2 : ZMod p)) (q := 1 - X),
    show (6 : (ZMod p)[X]).comp (1 - X) = 6 by simpa using Polynomial.C_comp (a := (6 : ZMod p)) (q := 1 - X),
    H_comp_one_sub p hp h5, hd]
  ring

private lemma M_dvd_iff (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (P : (ZMod p)[X]) :
    Mpoly p ∣ P ↔ P.eval (-1) = 0 ∧ P.eval 2 = 0 ∧ P.eval ((2 : ZMod p)⁻¹) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero p hp h5
  have h3 := three_ne_zero p hp h5
  have hM_eq : Mpoly p = C (2 : ZMod p) * ((X - C (-1)) * (X - C 2) * (X - C (2 : ZMod p)⁻¹)) := by
    unfold Mpoly
    have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    simp only [map_neg, map_one, map_inv₀, map_ofNat]
    have hfac : C (2 : ZMod p) * (X - C ((2 : ZMod p)⁻¹)) = 2 * X - 1 := by
      rw [mul_sub, ← map_mul, h2i, map_one, Polynomial.C_ofNat]
    calc (X + 1) * (X - 2) * (2 * X - 1)
        = (X + 1) * (X - 2) * (C (2 : ZMod p) * (X - C ((2 : ZMod p)⁻¹))) := by rw [hfac]
      _ = C (2 : ZMod p) * ((X - -1) * (X - 2) * (X - C ((2 : ZMod p)⁻¹))) := by ring
  have hunit : IsUnit (C (2 : ZMod p)) := isUnit_C.mpr (Ne.isUnit h2)
  have hcop : ∀ a b : ZMod p, a ≠ b → IsCoprime (X - C a : (ZMod p)[X]) (X - C b) := fun a b hab => by
    refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
    rw [show C ((b - a)⁻¹) * (X - C a) + -C ((b - a)⁻¹) * (X - C b) =
        C ((b - a)⁻¹ * (b - a)) by simp only [map_mul, map_sub]; ring,
      inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
  have hne1 : (-1 : ZMod p) ≠ 2 := fun h => h3 (by linear_combination -h)
  have hne2 : (-1 : ZMod p) ≠ (2 : ZMod p)⁻¹ := fun h => by
    have : (3 : ZMod p) = 0 := by
      have := congrArg (2 * ·) h
      rw [mul_inv_cancel₀ h2] at this; linear_combination -this
    exact h3 this
  have hne3 : (2 : ZMod p) ≠ (2 : ZMod p)⁻¹ := fun h => by
    have : (3 : ZMod p) = 0 := by
      have := congrArg (2 * ·) h
      rw [mul_inv_cancel₀ h2] at this; linear_combination this
    exact h3 this
  constructor
  · intro hd
    have h1 : (X - C (-1)) ∣ P := dvd_trans (by rw [hM_eq]; exact ⟨C 2 * (X - C 2) * (X - C (2 : ZMod p)⁻¹), by ring⟩) hd
    have h2d : (X - C 2) ∣ P := dvd_trans (by rw [hM_eq]; exact ⟨C 2 * (X - C (-1)) * (X - C (2 : ZMod p)⁻¹), by ring⟩) hd
    have h3d : (X - C (2 : ZMod p)⁻¹) ∣ P := dvd_trans (by rw [hM_eq]; exact ⟨C 2 * (X - C (-1)) * (X - C 2), by ring⟩) hd
    exact ⟨Polynomial.dvd_iff_isRoot.mp h1, Polynomial.dvd_iff_isRoot.mp h2d, Polynomial.dvd_iff_isRoot.mp h3d⟩
  · rintro ⟨hm1, h2r, hhi⟩
    have hd1 : (X - C (-1)) ∣ P := Polynomial.dvd_iff_isRoot.mpr hm1
    have hd2 : (X - C 2) ∣ P := Polynomial.dvd_iff_isRoot.mpr h2r
    have hd3 : (X - C (2 : ZMod p)⁻¹) ∣ P := Polynomial.dvd_iff_isRoot.mpr hhi
    have h12 : (X - C (-1)) * (X - C 2) ∣ P := (hcop _ _ hne1).mul_dvd hd1 hd2
    have h123 : (X - C (-1)) * (X - C 2) * (X - C (2 : ZMod p)⁻¹) ∣ P :=
      ((hcop _ _ hne2).mul_left (hcop _ _ hne3)).mul_dvd h12 hd3
    rw [hM_eq]
    rcases h123 with ⟨Q, hQ⟩
    exact ⟨C ((2 : ZMod p)⁻¹) * Q, by
      rw [hQ, show C (2 : ZMod p) * ((X - C (-1)) * (X - C 2) * (X - C (2 : ZMod p)⁻¹)) *
          (C ((2 : ZMod p)⁻¹) * Q) =
        (C (2 : ZMod p) * C ((2 : ZMod p)⁻¹)) *
          ((X - C (-1)) * (X - C 2) * (X - C (2 : ZMod p)⁻¹) * Q) by ring,
        ← map_mul, mul_inv_cancel₀ h2, map_one, one_mul]⟩

private lemma M_cases (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (p % 4 = 3 → Mpoly p ∣ H p) ∧
    (p % 4 = 1 → Mpoly p ∣ B p ∧ IsCoprime (Mpoly p) (H p) ∧ IsCoprime (Mpoly p) (B p).derivative) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero p hp h5
  have h3 := three_ne_zero p hp h5
  have h4 := four_ne_zero p hp h5
  set r := (p - 1) / 2
  have hhalf : (1 : ZMod p) - (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h2
    rw [mul_sub, mul_one, mul_inv_cancel₀ h2]; ring
  constructor
  · intro hp4
    have hrodd : Odd r := ⟨p / 4, by omega⟩
    have hsign : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := hrodd.neg_one_pow
    rw [M_dvd_iff p hp h5]
    have hm1 : (H p).eval (-1) = 0 := by
      have hrev := H_rev_aeval p hp h5 (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero)
      rw [show ∀ P : (ZMod p)[X], ∀ x : ZMod p, Polynomial.aeval x P = P.eval x from fun _ _ => rfl,
        inv_neg, inv_one, hsign] at hrev
      have hrev' : -(H p).eval (-1) = (H p).eval (-1) := by
        simpa only [neg_one_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          show algebraMap (ZMod p) (ZMod p) = RingHom.id _ from rfl, Polynomial.map_id] using hrev
      have h2x : (2 : ZMod p) * (H p).eval (-1) = 0 := by
        calc (2 : ZMod p) * (H p).eval (-1)
            = (H p).eval (-1) - (-(H p).eval (-1)) := by ring
          _ = (H p).eval (-1) - (H p).eval (-1) := by rw [hrev']
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp h2x).resolve_left h2
    have h2r : (H p).eval 2 = 0 := by
      have hc := congrArg (Polynomial.eval (2 : ZMod p)) (H_comp_one_sub p hp h5)
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hsign] at hc
      rw [show (1 - 2 : ZMod p) = -1 by norm_num, hm1] at hc
      exact (neg_eq_zero.mp (by simpa using hc.symm))
    have hhi : (H p).eval ((2 : ZMod p)⁻¹) = 0 := by
      have hc := congrArg (Polynomial.eval ((2 : ZMod p)⁻¹)) (H_comp_one_sub p hp h5)
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hsign, hhalf] at hc
      exact (mul_eq_zero.mp (by linear_combination hc : (2 : ZMod p) * (H p).eval ((2 : ZMod p)⁻¹) = 0)).resolve_left h2
    exact ⟨hm1, h2r, hhi⟩
  · intro hp4
    have hreven : Even r := ⟨p / 4, by omega⟩
    have hsign : (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := hreven.neg_one_pow
    have hMdvd : Mpoly p ∣ B p := by
      rw [M_dvd_iff p hp h5]
      have hB_half : (B p).eval ((2 : ZMod p)⁻¹) = 0 := by
        have hd := H_comp_one_sub_deriv_aeval p hp h5 ((2 : ZMod p)⁻¹)
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          show algebraMap (ZMod p) (ZMod p) = RingHom.id _ from rfl,
          Polynomial.map_id, RingHom.id_apply, hhalf, hsign, one_mul] at hd
        have h2x : (2 : ZMod p) * (H p).derivative.eval ((2 : ZMod p)⁻¹) = 0 := by
          calc (2 : ZMod p) * (H p).derivative.eval ((2 : ZMod p)⁻¹)
              = (H p).derivative.eval ((2 : ZMod p)⁻¹) - (-(H p).derivative.eval ((2 : ZMod p)⁻¹)) := by ring
            _ = (H p).derivative.eval ((2 : ZMod p)⁻¹) - (H p).derivative.eval ((2 : ZMod p)⁻¹) := by rw [hd]
            _ = 0 := sub_self _
        have hH'_half : (H p).derivative.eval ((2 : ZMod p)⁻¹) = 0 :=
          (mul_eq_zero.mp h2x).resolve_left h2
        unfold B
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, hH'_half, mul_zero,
          add_zero, mul_inv_cancel₀ h2, sub_self, zero_mul]
      have hB_m1 : (B p).eval (-1) = 0 := by
        have hrev := H_rev_deriv_aeval p hp h5 (-1 : ZMod p) (neg_ne_zero.mpr one_ne_zero)
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          show algebraMap (ZMod p) (ZMod p) = RingHom.id _ from rfl,
          Polynomial.map_id, inv_neg, inv_one] at hrev
        have hp1 : (-1 : ZMod p) ^ ((p - 1) / 2 - 1) = -1 := by
          have ho : Odd (r - 1) := by
            rcases hreven with ⟨k, hk⟩
            have hkpos : 0 < k := by omega
            exact ⟨k - 1, by omega⟩
          exact ho.neg_one_pow
        have hp2 : (-1 : ZMod p) ^ ((p - 1) / 2 - 2) = 1 := by
          have he : Even (r - 2) := by
            rcases hreven with ⟨k, hk⟩
            have hkpos : 0 < k := by omega
            exact ⟨k - 1, by omega⟩
          exact he.neg_one_pow
        rw [hp1, hp2] at hrev
        have hr := r_cast_eq p hp h5
        have hH'_m1 : 4 * (H p).derivative.eval (-1) = (H p).eval (-1) := by
          apply mul_left_cancel₀ h2
          rw [show (2 : ZMod p) * (4 * (H p).derivative.eval (-1)) =
              4 * (2 * (H p).derivative.eval (-1)) by ring]
          have h2H' : 2 * (H p).derivative.eval (-1) =
              -(((p - 1) / 2 : ℕ) : ZMod p) * (H p).eval (-1) := by
            linear_combination hrev
          rw [h2H', hr]
          field_simp [h2, h4]; ring
        unfold B
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
        linear_combination -3 * hH'_m1
      have hB_2 : (B p).eval 2 = 0 := by
        have hc := congrArg (Polynomial.eval (2 : ZMod p)) (B_comp_one_sub p hp h5)
        simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
          hsign] at hc
        rw [show (1 - 2 : ZMod p) = -1 by norm_num, hB_m1] at hc
        exact (neg_eq_zero.mp (by simpa using hc.symm))
      exact ⟨hB_m1, hB_2, hB_half⟩
    have hMcopH : IsCoprime (Mpoly p) (H p) := by
      rcases hMdvd with ⟨Q, hQ⟩
      obtain ⟨u, v, huv⟩ := B_isCoprime_H p hp h5
      exact ⟨u * Q, v, by rw [← huv, hQ]; ring⟩
    have hMcopB' : IsCoprime (Mpoly p) (B p).derivative := by
      have hlin : ∀ a : ZMod p, (B p).eval a = 0 → a ≠ 0 → a ≠ 1 → (Lpoly p).eval a ≠ 0 →
          IsCoprime (X - C a : (ZMod p)[X]) (B p).derivative := fun a hBa ha0 ha1 hLa => by
        have hne : (B p).derivative.eval a ≠ 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using
            B_simple p hp h5 (ZMod p) a
              (by simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hBa)
              ha0 ha1
              (by simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hLa)
        have hnd : ¬ (X - C a : (ZMod p)[X]) ∣ (B p).derivative := by
          rwa [Polynomial.dvd_iff_isRoot]
        exact (Polynomial.prime_X_sub_C a).coprime_iff_not_dvd.mpr hnd
      obtain ⟨hBm1, hB2, hBhalf⟩ := (M_dvd_iff p hp h5 (B p)).mp hMdvd
      have hLm1 : (Lpoly p).eval (-1) ≠ 0 := by
        unfold Lpoly; simp; convert h3 using 1; norm_num
      have hL2 : (Lpoly p).eval 2 ≠ 0 := by
        unfold Lpoly; simp; convert h3 using 1; norm_num
      have hLhalf : (Lpoly p).eval ((2 : ZMod p)⁻¹) ≠ 0 := by
        unfold Lpoly
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_one, Polynomial.eval_X]
        have hval : (2 : ZMod p)⁻¹ ^ 2 - (2 : ZMod p)⁻¹ + 1 = 3 * (4 : ZMod p)⁻¹ := by
          field_simp [h2, h4]; norm_num
        rw [hval]
        exact mul_ne_zero h3 (inv_ne_zero h4)
      have hc1 := hlin (-1) hBm1 (neg_ne_zero.mpr one_ne_zero)
        (fun h => h2 (by linear_combination -h)) hLm1
      have hc2 := hlin 2 hB2 h2 (fun h => by
        have h10 : (1 : ZMod p) = 0 := by linear_combination h
        exact one_ne_zero h10) hL2
      have hc3 := hlin ((2 : ZMod p)⁻¹) hBhalf (inv_ne_zero h2)
        (fun h => one_ne_zero (by
          have ht := congrArg (2 * ·) h
          rw [mul_inv_cancel₀ h2, mul_one] at ht
          linear_combination -ht : (1 : ZMod p) = 0)) hLhalf
      have hM_eq : Mpoly p = C (2 : ZMod p) * ((X - C (-1)) * (X - C 2) * (X - C (2 : ZMod p)⁻¹)) := by
        unfold Mpoly
        have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
        simp only [map_neg, map_one, map_inv₀, map_ofNat]
        have hfac : C (2 : ZMod p) * (X - C ((2 : ZMod p)⁻¹)) = 2 * X - 1 := by
          rw [mul_sub, ← map_mul, h2i, map_one, Polynomial.C_ofNat]
        calc (X + 1) * (X - 2) * (2 * X - 1)
            = (X + 1) * (X - 2) * (C (2 : ZMod p) * (X - C ((2 : ZMod p)⁻¹))) := by rw [hfac]
          _ = C (2 : ZMod p) * ((X - -1) * (X - 2) * (X - C ((2 : ZMod p)⁻¹))) := by ring
      rw [hM_eq]
      have hC2 : IsCoprime (C (2 : ZMod p)) (B p).derivative :=
        ⟨C ((2 : ZMod p)⁻¹), 0, by rw [← map_mul, inv_mul_cancel₀ h2, map_one, zero_mul, add_zero]⟩
      exact hC2.mul_left ((hc1.mul_left hc2).mul_left hc3)
    exact ⟨hMdvd, hMcopH, hMcopB'⟩

end OMA.P_arxiv_2611_14502_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502_c2.main := by
  intro p hp h5
  have hBm := OMA.P_arxiv_2611_14502_c2.B_monic_and_natDegree p hp h5
  have hL := OMA.P_arxiv_2611_14502_c2.L_cases p hp h5
  have hM := OMA.P_arxiv_2611_14502_c2.M_cases p hp h5
  exact ⟨OMA.P_arxiv_2611_14502_c2.dwork_mod_p p hp h5,
    OMA.P_arxiv_2611_14502_c2.coeffF_trunc p hp h5,
    OMA.P_arxiv_2611_14502_c2.lm_identity p,
    OMA.P_arxiv_2611_14502_c2.pf_ode_H p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_eval_zero p,
    OMA.P_arxiv_2611_14502_c2.H_eval_one p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_comp_one_sub p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_reverse p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_monic p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_natDegree p hp h5,
    OMA.P_arxiv_2611_14502_c2.H_squarefree p hp h5,
    OMA.P_arxiv_2611_14502_c2.AB_reduction p hp h5,
    OMA.P_arxiv_2611_14502_c2.riccati_poly p hp h5,
    hBm.1, hBm.2,
    OMA.P_arxiv_2611_14502_c2.B_isCoprime_H p hp h5,
    OMA.P_arxiv_2611_14502_c2.B_simple p hp h5,
    hL.1, hL.2, hM.1, hM.2⟩
