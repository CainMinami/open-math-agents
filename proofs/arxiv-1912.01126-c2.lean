import OMAStatements.S_arxiv_1912_01126_c2

namespace OMA.P_arxiv_1912_01126_c2

open PowerSeries
open scoped Matrix
open OMA.S_arxiv_1912_01126_c2

/-! ### Part 1: Catalan generating function and Bell-matrix identifications -/

private lemma catalanSeriesR_eq {R : Type*} [CommRing R] :
    catalanSeriesR R = 1 + X * catalanSeriesR R ^ 2 := by
  ext n
  cases n with
  | zero => simp [catalanSeriesR]
  | succ m =>
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add, coeff_succ_X_mul]
    rw [sq, coeff_mul, show coeff (m + 1) (catalanSeriesR R) = (catalan (m + 1) : R) from
      PowerSeries.coeff_mk _ _, catalan_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (catalanSeriesR R) * coeff j (catalanSeriesR R)) m,
      Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by
      simp [catalanSeriesR, PowerSeries.coeff_mk]

private lemma catalanSeriesR_subst_eq {R : Type*} [CommRing R] (u : PowerSeries R)
    (hu : constantCoeff u = 0) :
    (catalanSeriesR R).subst u = 1 + u * ((catalanSeriesR R).subst u) ^ 2 := by
  have hs : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have h := congrArg (PowerSeries.subst u) (catalanSeriesR_eq (R := R))
  have h1 : (1 : PowerSeries R).subst u = 1 := by
    simpa [map_one] using PowerSeries.subst_C (a := u) (1 : R)
  rw [PowerSeries.subst_add hs, h1, PowerSeries.subst_mul hs,
    PowerSeries.subst_X hs, PowerSeries.subst_pow hs] at h
  exact h

private lemma denR_mul_inv {R : Type*} [CommRing R] (a c : R) :
    denR a c * PowerSeries.invOfUnit (denR a c) 1 = 1 :=
  PowerSeries.mul_invOfUnit (denR a c) 1 (by simp [denR])

private lemma inv_mul_denR {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.invOfUnit (denR a c) 1 * denR a c = 1 :=
  PowerSeries.invOfUnit_mul (denR a c) 1 (by simp [denR])

private lemma rGR_quad {R : Type*} [CommRing R] (a b c d : R) :
    denR a c * rGR a b c d = (1 + X) + X ^ 2 * (C b + C d * X) * (rGR a b c d) ^ 2 := by
  set invD := PowerSeries.invOfUnit (denR a c) 1
  set u := X ^ 2 * (1 + X) * (C b + C d * X) * invD ^ 2
  have hu : constantCoeff u = 0 := by simp [u]
  have hcat := catalanSeriesR_subst_eq u hu
  have hmul : denR a c * invD = 1 := denR_mul_inv a c
  have hG : rGR a b c d = (1 + X) * invD * (catalanSeriesR R).subst u := rfl
  calc denR a c * rGR a b c d
      = (denR a c * invD) * ((1 + X) * (catalanSeriesR R).subst u) := by rw [hG]; ring
    _ = (1 + X) * (1 + u * ((catalanSeriesR R).subst u) ^ 2) := by
        rw [hmul, one_mul]; exact congrArg ((1 + X) * ·) hcat
    _ = (1 + X) + X ^ 2 * (C b + C d * X) * ((1 + X) * invD * (catalanSeriesR R).subst u) ^ 2 := by
        simp only [u]; ring
    _ = (1 + X) + X ^ 2 * (C b + C d * X) * (rGR a b c d) ^ 2 := by rw [hG]

private lemma rG2R_quad {R : Type*} [CommRing R] (a b c d : R) :
    denR a c * rG2R a b c d = (1 + X) + X * (1 + C b * X + C d * X ^ 2) * (rG2R a b c d) ^ 2 := by
  set invD := PowerSeries.invOfUnit (denR a c) 1
  set u := X * (1 + X) * (1 + C b * X + C d * X ^ 2) * invD ^ 2
  have hu : constantCoeff u = 0 := by simp [u]
  have hcat := catalanSeriesR_subst_eq u hu
  have hmul : denR a c * invD = 1 := denR_mul_inv a c
  have hG : rG2R a b c d = (1 + X) * invD * (catalanSeriesR R).subst u := rfl
  calc denR a c * rG2R a b c d
      = (denR a c * invD) * ((1 + X) * (catalanSeriesR R).subst u) := by rw [hG]; ring
    _ = (1 + X) * (1 + u * ((catalanSeriesR R).subst u) ^ 2) := by
        rw [hmul, one_mul]; exact congrArg ((1 + X) * ·) hcat
    _ = (1 + X) + X * (1 + C b * X + C d * X ^ 2) * ((1 + X) * invD * (catalanSeriesR R).subst u) ^ 2 := by
        simp only [u]; ring
    _ = (1 + X) + X * (1 + C b * X + C d * X ^ 2) * (rG2R a b c d) ^ 2 := by rw [hG]

private lemma rGR_eq_rG {K : Type*} [Field K] (a b c d : K) :
    rGR a b c d = rG a b c d := by
  have hd : denR a c = den a c := rfl
  have hc : catalanSeriesR K = catalanSeries K := rfl
  have hinv : PowerSeries.invOfUnit (den a c) 1 = (den a c)⁻¹ := by
    have h1 : den a c * PowerSeries.invOfUnit (den a c) 1 = 1 := by
      rw [← hd]; exact denR_mul_inv a c
    have hne : constantCoeff (den a c) ≠ 0 := by simp [den]
    have h2 : den a c * (den a c)⁻¹ = 1 := PowerSeries.mul_inv_cancel (den a c) hne
    calc PowerSeries.invOfUnit (den a c) 1
        = (den a c)⁻¹ * (den a c * PowerSeries.invOfUnit (den a c) 1) := by
          rw [← mul_assoc, mul_comm (den a c)⁻¹ (den a c), h2, one_mul]
      _ = (den a c)⁻¹ := by rw [h1, mul_one]
  unfold rGR rG arg
  dsimp only
  have hinv2 : (den a c)⁻¹ ^ 2 = ((den a c) ^ 2)⁻¹ := by
    have hne : constantCoeff (den a c) ≠ 0 := by simp [den]
    have hne2 : constantCoeff ((den a c) ^ 2) ≠ 0 := by simp [den]
    have h1 : (den a c) ^ 2 * (den a c)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel (den a c) hne, one_pow]
    have h2 : (den a c) ^ 2 * ((den a c) ^ 2)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel ((den a c) ^ 2) hne2
    calc (den a c)⁻¹ ^ 2
        = ((den a c) ^ 2)⁻¹ * ((den a c) ^ 2 * (den a c)⁻¹ ^ 2) := by
          rw [← mul_assoc, mul_comm ((den a c) ^ 2)⁻¹, h2, one_mul]
      _ = ((den a c) ^ 2)⁻¹ := by rw [h1, mul_one]
  rw [hd, hc, hinv, hinv2]

private lemma rG2R_eq_rG2 {K : Type*} [Field K] (a b c d : K) :
    rG2R a b c d = rG2 a b c d := by
  have hd : denR a c = den a c := rfl
  have hc : catalanSeriesR K = catalanSeries K := rfl
  have hinv : PowerSeries.invOfUnit (den a c) 1 = (den a c)⁻¹ := by
    have h1 : den a c * PowerSeries.invOfUnit (den a c) 1 = 1 := by
      rw [← hd]; exact denR_mul_inv a c
    have hne : constantCoeff (den a c) ≠ 0 := by simp [den]
    have h2 : den a c * (den a c)⁻¹ = 1 := PowerSeries.mul_inv_cancel (den a c) hne
    calc PowerSeries.invOfUnit (den a c) 1
        = (den a c)⁻¹ * (den a c * PowerSeries.invOfUnit (den a c) 1) := by
          rw [← mul_assoc, mul_comm (den a c)⁻¹ (den a c), h2, one_mul]
      _ = (den a c)⁻¹ := by rw [h1, mul_one]
  unfold rG2R rG2 arg2
  dsimp only
  have hinv2 : (den a c)⁻¹ ^ 2 = ((den a c) ^ 2)⁻¹ := by
    have hne : constantCoeff (den a c) ≠ 0 := by simp [den]
    have hne2 : constantCoeff ((den a c) ^ 2) ≠ 0 := by simp [den]
    have h1 : (den a c) ^ 2 * (den a c)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel (den a c) hne, one_pow]
    have h2 : (den a c) ^ 2 * ((den a c) ^ 2)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel ((den a c) ^ 2) hne2
    calc (den a c)⁻¹ ^ 2
        = ((den a c) ^ 2)⁻¹ * ((den a c) ^ 2 * (den a c)⁻¹ ^ 2) := by
          rw [← mul_assoc, mul_comm ((den a c) ^ 2)⁻¹, h2, one_mul]
      _ = ((den a c) ^ 2)⁻¹ := by rw [h1, mul_one]
  rw [hd, hc, hinv, hinv2]

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp
  | succ m => simp [coeff_succ_X_mul]

private lemma rGR_const {R : Type*} [CommRing R] (a b c d : R) :
    constantCoeff (rGR a b c d) = 1 := by
  have h := congrArg constantCoeff (rGR_quad a b c d)
  simpa [denR] using h

private lemma rG2R_const {R : Type*} [CommRing R] (a b c d : R) :
    constantCoeff (rG2R a b c d) = 1 := by
  have h := congrArg constantCoeff (rG2R_quad a b c d)
  simpa [denR] using h

private lemma bell_rG {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K)
    (h00 : t 0 0 = 1) (h10 : t 1 0 = a + 1)
    (hzero : ∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0)
    (hrec : ∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
        + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1)) :
    ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG a b c d * rF a b c d ^ k) := by
  rw [← rGR_eq_rG, show rF a b c d = X * rGR a b c d by simp [rF, rGR_eq_rG]]
  set G := rGR a b c d
  have hG0 : constantCoeff G = 1 := rGR_const a b c d
  have hq : G = (1 + X) + (C a * X + C c * X ^ 2) * G + X * (C b + C d * X) * (G * (X * G)) := by
    have := rGR_quad a b c d; simp only [denR] at this; linear_combination this
  have hQrec : ∀ k : ℕ, 1 ≤ k →
      G * (X * G) ^ k = (X + X ^ 2) * (G * (X * G) ^ (k - 1)) +
        (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) +
        X * (C b + C d * X) * (G * (X * G) ^ (k + 1)) := fun k hk => by
    have he : G * (X * G) ^ k = G * (X * G) ^ (k - 1) * (X * G) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    have hpow1 : G * (X * G) ^ (k - 1) * (X * G) = G * (X * G) ^ k := he.symm
    have hpow2 : G * (X * G) ^ (k - 1) * (X * G) ^ 2 = G * (X * G) ^ (k + 1) := by
      rw [mul_assoc, ← pow_add, show k - 1 + 2 = k + 1 by omega]
    calc G * (X * G) ^ k
        = G * (X * G) ^ (k - 1) * (X * G) := he
      _ = G * (X * G) ^ (k - 1) *
            ((X + X ^ 2) + (C a * X + C c * X ^ 2) * (X * G) + X * (C b + C d * X) * (X * G) ^ 2) := by
          congr 1; linear_combination X * hq
      _ = (X + X ^ 2) * (G * (X * G) ^ (k - 1)) +
            (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) +
            X * (C b + C d * X) * (G * (X * G) ^ (k + 1)) := by
          linear_combination (C a * X + C c * X ^ 2) * hpow1 + X * (C b + C d * X) * hpow2
  have hcoeff_van : ∀ n k : ℕ, n < k → PowerSeries.coeff n (G * (X * G) ^ k) = 0 := fun n k hlt => by
    rw [show G * (X * G) ^ k = X ^ k * G ^ (k + 1) by ring, coeff_X_pow_mul']
    simp [Nat.not_le_of_lt hlt]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    by_cases hgt : n < k
    · rw [hzero n k (Or.inr (by exact_mod_cast hgt)), hcoeff_van n k hgt]
    · match n with
      | 0 =>
        have hk0 : k = 0 := by omega
        subst hk0
        rw [Nat.cast_zero, h00, pow_zero, mul_one, coeff_zero_eq_constantCoeff, hG0]
      | 1 =>
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl
        · simp only [Nat.cast_one, Nat.cast_zero, h10, pow_zero, mul_one]
          have hc := congrArg (PowerSeries.coeff 1) hq
          rw [show (C a * X + C c * X ^ 2) * G = X * (C a * G) + X ^ 2 * (C c * G) by ring,
              show X * (C b + C d * X) * (G * (X * G)) = X ^ 2 * ((C b + C d * X) * G ^ 2) by ring] at hc
          simp only [map_add, coeff_one, coeff_X, coeff_succ_X_mul, coeff_X_pow_mul', coeff_C_mul,
            coeff_zero_eq_constantCoeff, hG0] at hc
          norm_num at hc
          linear_combination hc.symm
        · have hr := hrec 1 1 (by omega) (by omega) (by decide)
          simp only [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) - 2 = -1 by omega,
            show (1 : ℤ) + 1 = 2 by omega] at hr
          simp only [Nat.cast_one]
          rw [hr, h00, hzero 0 1 (Or.inr (by omega)), hzero 0 2 (Or.inr (by omega)),
            hzero (-1) 0 (Or.inr (by omega)), hzero (-1) 1 (Or.inr (by omega)),
            hzero (-1) 2 (Or.inr (by omega))]
          rw [show G * (X * G) ^ 1 = X * G ^ 2 by ring, coeff_succ_X_mul]
          rw [sq, coeff_zero_eq_constantCoeff, map_mul, hG0, mul_one]; ring
      | m + 2 =>
        have hr := hrec (m + 2) k (by omega) (by omega) (by
          intro h; have := congrArg Prod.fst h; simp at this; omega)
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, pow_zero, mul_one]
          have hc := congrArg (PowerSeries.coeff (m + 2)) hq
          have hrc : t ((m : ℤ) + 2) 0 =
              t ((m + 1 : ℕ) : ℤ) (-1) + a * t ((m + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) +
              b * t ((m + 1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) + t (m : ℤ) (-1) +
              c * t (m : ℤ) ((0 : ℕ) : ℤ) + d * t (m : ℤ) ((1 : ℕ) : ℤ) := by
            simp only [Nat.cast_zero] at hr
            rw [show ((m : ℤ) + 2) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
              show ((m : ℤ) + 2) - 2 = (m : ℤ) by ring,
              show (0 : ℤ) - 1 = -1 by ring,
              show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by ring] at hr
            exact hr
          rw [hrc, hzero ((m + 1 : ℕ) : ℤ) (-1) (Or.inl (by omega)), hzero (m : ℤ) (-1) (Or.inl (by omega)),
            ih (m + 1) (by omega) 0, ih (m + 1) (by omega) 1,
            ih m (by omega) 0, ih m (by omega) 1]
          rw [hc]
          rw [show (C a * X + C c * X ^ 2) * G = X * (C a * G) + X ^ 2 * (C c * G) by ring,
            show X * (C b + C d * X) * (G * (X * G)) =
              X * (C b * (G * (X * G))) + X ^ 2 * (C d * (G * (X * G))) by ring]
          simp only [map_add, coeff_one, coeff_X, show (m + 2 ≠ 0) by omega, show (m + 2 ≠ 1) by omega,
            ↓reduceIte, zero_add, coeff_X_mul_eq, coeff_X_pow_mul', coeff_C_mul, pow_zero, pow_one, mul_one]
          have hm1 : m + 2 - 1 = m + 1 := by omega
          have hm2 : m + 2 - 2 = m := by omega
          have hle2 : 2 ≤ m + 2 := by omega
          simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, hle2, hm1, hm2]
          ring
        · have hk1 : 1 ≤ k := by omega
          have hc := congrArg (PowerSeries.coeff (m + 2)) (hQrec k hk1)
          have hrc : t ((m + 2 : ℕ) : ℤ) (k : ℤ) =
              t ((m + 1 : ℕ) : ℤ) ((k - 1 : ℕ) : ℤ) + a * t ((m + 1 : ℕ) : ℤ) (k : ℤ) +
              b * t ((m + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) + t (m : ℤ) ((k - 1 : ℕ) : ℤ) +
              c * t (m : ℤ) (k : ℤ) + d * t (m : ℤ) ((k + 1 : ℕ) : ℤ) := by
            rw [show ((m : ℤ) + 2) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
              show ((m : ℤ) + 2) - 2 = (m : ℤ) by ring,
              show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
              show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hr
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hr
          rw [hrc, ih (m + 1) (by omega) (k - 1), ih (m + 1) (by omega) k, ih (m + 1) (by omega) (k + 1),
            ih m (by omega) (k - 1), ih m (by omega) k, ih m (by omega) (k + 1), hc]
          rw [show (X + X ^ 2) * (G * (X * G) ^ (k - 1)) =
                X * (G * (X * G) ^ (k - 1)) + X ^ 2 * (G * (X * G) ^ (k - 1)) by ring,
              show (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) =
                X * (C a * (G * (X * G) ^ k)) + X ^ 2 * (C c * (G * (X * G) ^ k)) by ring,
              show X * (C b + C d * X) * (G * (X * G) ^ (k + 1)) =
                X * (C b * (G * (X * G) ^ (k + 1))) + X ^ 2 * (C d * (G * (X * G) ^ (k + 1))) by ring]
          simp only [map_add, coeff_X_mul_eq, coeff_X_pow_mul', coeff_C_mul]
          have hm1 : m + 2 - 1 = m + 1 := by omega
          have hm2 : m + 2 - 2 = m := by omega
          have hle2 : 2 ≤ m + 2 := by omega
          simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, hle2, hm1, hm2]
          ring

private lemma bell_rG2 {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K)
    (h00 : t 0 0 = 1) (h10 : t 1 0 = a + 2)
    (hzero : ∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0)
    (hrec : ∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
      t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
        + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1) + t n (k + 1)) :
    ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG2 a b c d * rF2 a b c d ^ k) := by
  rw [← rG2R_eq_rG2, show rF2 a b c d = X * rG2R a b c d by simp [rF2, rG2R_eq_rG2]]
  set G := rG2R a b c d
  have hG0 : constantCoeff G = 1 := rG2R_const a b c d
  have hq : G = (1 + X) + (C a * X + C c * X ^ 2) * G + (1 + C b * X + C d * X ^ 2) * (G * (X * G)) := by
    have := rG2R_quad a b c d; simp only [denR] at this; linear_combination this
  have hQrec : ∀ k : ℕ, 1 ≤ k →
      G * (X * G) ^ k = (X + X ^ 2) * (G * (X * G) ^ (k - 1)) +
        (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) +
        (1 + C b * X + C d * X ^ 2) * (G * (X * G) ^ (k + 1)) := fun k hk => by
    have he : G * (X * G) ^ k = G * (X * G) ^ (k - 1) * (X * G) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    have hpow1 : G * (X * G) ^ (k - 1) * (X * G) = G * (X * G) ^ k := he.symm
    have hpow2 : G * (X * G) ^ (k - 1) * (X * G) ^ 2 = G * (X * G) ^ (k + 1) := by
      rw [mul_assoc, ← pow_add, show k - 1 + 2 = k + 1 by omega]
    calc G * (X * G) ^ k
        = G * (X * G) ^ (k - 1) * (X * G) := he
      _ = G * (X * G) ^ (k - 1) *
            ((X + X ^ 2) + (C a * X + C c * X ^ 2) * (X * G) + (1 + C b * X + C d * X ^ 2) * (X * G) ^ 2) := by
          congr 1; linear_combination X * hq
      _ = (X + X ^ 2) * (G * (X * G) ^ (k - 1)) +
            (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) +
            (1 + C b * X + C d * X ^ 2) * (G * (X * G) ^ (k + 1)) := by
          linear_combination (C a * X + C c * X ^ 2) * hpow1 + (1 + C b * X + C d * X ^ 2) * hpow2
  have hcoeff_van : ∀ n k : ℕ, n < k → PowerSeries.coeff n (G * (X * G) ^ k) = 0 := fun n k hlt => by
    rw [show G * (X * G) ^ k = X ^ k * G ^ (k + 1) by ring, coeff_X_pow_mul']
    simp [Nat.not_le_of_lt hlt]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    -- Downward induction on k from n to 0!
    suffices hdown : ∀ d : ℕ, d ≤ n → t n ((n - d : ℕ) : ℤ) = PowerSeries.coeff n (G * (X * G) ^ (n - d)) by
      intro k
      by_cases hgt : n < k
      · rw [hzero n k (Or.inr (by exact_mod_cast hgt)), hcoeff_van n k hgt]
      · have := hdown (n - k) (Nat.sub_le n k)
        rw [Nat.sub_sub_self (Nat.le_of_not_lt hgt)] at this
        exact this
    intro d hd
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      match n with
      | 0 => rw [Nat.cast_zero, h00, pow_zero, mul_one, coeff_zero_eq_constantCoeff, hG0]
      | m + 1 =>
        have hr := hrec (m + 1) (m + 1) (by omega) (by omega) (by
          intro h; have := congrArg Prod.snd h; simp at this; omega)
        have hrc : t ((m + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) =
            t (m : ℤ) (m : ℤ) + a * t (m : ℤ) ((m + 1 : ℕ) : ℤ) +
            b * t (m : ℤ) ((m + 2 : ℕ) : ℤ) + t ((m : ℤ) - 1) (m : ℤ) +
            c * t ((m : ℤ) - 1) ((m + 1 : ℕ) : ℤ) + d * t ((m : ℤ) - 1) ((m + 2 : ℕ) : ℤ) +
            t ((m + 1 : ℕ) : ℤ) ((m + 2 : ℕ) : ℤ) := by
          rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring,
            show ((m : ℤ) + 1) - 2 = (m : ℤ) - 1 by ring,
            show ((m : ℤ) + 1) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hr
          simpa only [Nat.cast_add, Nat.cast_one] using hr
        rw [hrc,
          hzero (m : ℤ) ((m + 1 : ℕ) : ℤ) (Or.inr (by omega)),
          hzero (m : ℤ) ((m + 2 : ℕ) : ℤ) (Or.inr (by omega)),
          hzero ((m : ℤ) - 1) (m : ℤ) (Or.inr (by omega)),
          hzero ((m : ℤ) - 1) ((m + 1 : ℕ) : ℤ) (Or.inr (by omega)),
          hzero ((m : ℤ) - 1) ((m + 2 : ℕ) : ℤ) (Or.inr (by omega)),
          hzero ((m + 1 : ℕ) : ℤ) ((m + 2 : ℕ) : ℤ) (Or.inr (by omega)),
          ih m (by omega) m]
        rw [show G * (X * G) ^ (m + 1) = X ^ (m + 1) * G ^ (m + 2) by ring,
            show G * (X * G) ^ m = X ^ m * G ^ (m + 1) by ring,
            coeff_X_pow_mul', coeff_X_pow_mul']
        simp [coeff_zero_eq_constantCoeff, hG0]
    | succ d' ihd =>
      set k := n - (d' + 1)
      have hk_succ : k + 1 = n - d' := by omega
      match n with
      | 0 => omega
      | 1 =>
        have hd0 : d' = 0 := by omega
        subst hd0
        have hk0 : k = 0 := by omega
        rw [hk0]
        simp only [Nat.cast_one, Nat.cast_zero, h10, pow_zero, mul_one]
        have hc := congrArg (PowerSeries.coeff 1) hq
        rw [show (1 + C b * X + C d * X ^ 2) * (G * (X * G)) =
            X * (G ^ 2) + X ^ 2 * (C b * G ^ 2) + X ^ 3 * (C d * G ^ 2) by ring,
            show (C a * X + C c * X ^ 2) * G = X * (C a * G) + X ^ 2 * (C c * G) by ring] at hc
        simp only [map_add, coeff_one, coeff_X, coeff_succ_X_mul, coeff_X_pow_mul', coeff_C_mul,
          coeff_zero_eq_constantCoeff, map_mul, map_pow, hG0] at hc
        norm_num at hc
        linear_combination hc.symm
      | m + 2 =>
        have hr := hrec (m + 2) k (by omega) (by omega) (by
          intro h; have := congrArg Prod.fst h; simp at this; omega)
        by_cases hk0 : k = 0
        · rw [hk0]
          have hc := congrArg (PowerSeries.coeff (m + 2)) hq
          rw [hk0] at hr
          have hrc : t ((m + 2 : ℕ) : ℤ) ((0 : ℕ) : ℤ) =
              t ((m + 1 : ℕ) : ℤ) (-1) + a * t ((m + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) +
              b * t ((m + 1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) + t (m : ℤ) (-1) +
              c * t (m : ℤ) ((0 : ℕ) : ℤ) + d * t (m : ℤ) ((1 : ℕ) : ℤ) +
              t ((m + 2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := by
            rw [show ((m : ℤ) + 2) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
              show ((m : ℤ) + 2) - 2 = (m : ℤ) by ring,
              show ((0 : ℕ) : ℤ) - 1 = -1 by ring,
              show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by ring] at hr
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hr
          rw [hrc, hzero ((m + 1 : ℕ) : ℤ) (-1) (Or.inl (by omega)), hzero (m : ℤ) (-1) (Or.inl (by omega)),
            ih (m + 1) (by omega) 0, ih (m + 1) (by omega) 1,
            ih m (by omega) 0, ih m (by omega) 1,
            show t ((m + 2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = PowerSeries.coeff (m + 2) (G * (X * G) ^ 1) by
              have h1 := ihd (by omega); rwa [← hk_succ, hk0] at h1]
          simp only [pow_zero, mul_one, pow_one]
          rw [hc, show (C a * X + C c * X ^ 2) * G = X * (C a * G) + X ^ 2 * (C c * G) by ring,
            show (1 + C b * X + C d * X ^ 2) * (G * (X * G)) =
              (G * (X * G)) + X * (C b * (G * (X * G))) + X ^ 2 * (C d * (G * (X * G))) by ring]
          simp only [map_add, coeff_one, coeff_X, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega,
            ↓reduceIte, zero_add, coeff_X_mul_eq, coeff_X_pow_mul', coeff_C_mul]
          have hm1 : m + 2 - 1 = m + 1 := by omega
          have hm2 : m + 2 - 2 = m := by omega
          have hle2 : 2 ≤ m + 2 := by omega
          simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, hle2, hm1, hm2]
          ring
        · have hk1 : 1 ≤ k := by omega
          have hc := congrArg (PowerSeries.coeff (m + 2)) (hQrec k hk1)
          have hrc : t ((m + 2 : ℕ) : ℤ) (k : ℤ) =
              t ((m + 1 : ℕ) : ℤ) ((k - 1 : ℕ) : ℤ) + a * t ((m + 1 : ℕ) : ℤ) (k : ℤ) +
              b * t ((m + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) + t (m : ℤ) ((k - 1 : ℕ) : ℤ) +
              c * t (m : ℤ) (k : ℤ) + d * t (m : ℤ) ((k + 1 : ℕ) : ℤ) +
              t ((m + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) := by
            rw [show ((m : ℤ) + 2) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
              show ((m : ℤ) + 2) - 2 = (m : ℤ) by ring,
              show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
              show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hr
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hr
          rw [hrc, ih (m + 1) (by omega) (k - 1), ih (m + 1) (by omega) k, ih (m + 1) (by omega) (k + 1),
            ih m (by omega) (k - 1), ih m (by omega) k, ih m (by omega) (k + 1),
            show t ((m + 2 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) = PowerSeries.coeff (m + 2) (G * (X * G) ^ (k + 1)) by
              have h1 := ihd (by omega); rwa [← hk_succ] at h1, hc]
          rw [show (X + X ^ 2) * (G * (X * G) ^ (k - 1)) =
                X * (G * (X * G) ^ (k - 1)) + X ^ 2 * (G * (X * G) ^ (k - 1)) by ring,
              show (C a * X + C c * X ^ 2) * (G * (X * G) ^ k) =
                X * (C a * (G * (X * G) ^ k)) + X ^ 2 * (C c * (G * (X * G) ^ k)) by ring,
              show (1 + C b * X + C d * X ^ 2) * (G * (X * G) ^ (k + 1)) =
                (G * (X * G) ^ (k + 1)) + X * (C b * (G * (X * G) ^ (k + 1))) +
                X ^ 2 * (C d * (G * (X * G) ^ (k + 1))) by ring]
          simp only [map_add, coeff_X_mul_eq, coeff_X_pow_mul', coeff_C_mul]
          have hm1 : m + 2 - 1 = m + 1 := by omega
          have hm2 : m + 2 - 2 = m := by omega
          have hle2 : 2 ≤ m + 2 := by omega
          simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, hle2, hm1, hm2]
          ring

/-! ### Part 2: Heilermann's theorem via orthogonal polynomials -/

private lemma heilermann {K : Type*} [Field K] (F : ℕ → PowerSeries K) (s t : ℕ → K)
    (hconst : ∀ k, constantCoeff (F k) = 1)
    (hj : ∀ k, F k * (1 - C (s k) * X - C (t k) * X ^ 2 * F (k + 1)) = 1)
    (n : ℕ) :
    hankelDet (F 0) n = ∏ i : Fin n, ∏ m ∈ Finset.range i.1, t m := by
  -- Mutual recursion: pair (P k, P (k + 1))!
  let pp : ℕ → Polynomial K × Polynomial K := fun k =>
    Nat.rec (1, Polynomial.X - Polynomial.C (s 0))
      (fun j p => (p.2, (Polynomial.X - Polynomial.C (s (j + 1))) * p.2 - Polynomial.C (t j) * p.1)) k
  let Q : ℕ → Polynomial K := fun k => (pp k).1
  have hQ0 : Q 0 = 1 := rfl
  have hQ1 : Q 1 = Polynomial.X - Polynomial.C (s 0) := rfl
  have hQrec : ∀ k : ℕ, Q (k + 2) =
      (Polynomial.X - Polynomial.C (s (k + 1))) * Q (k + 1) - Polynomial.C (t k) * Q k := by
    intro k; simp only [Q, pp]
  -- Linear functional φ(p) = ∑ p.coeff j * coeff j (F 0)
  let φ : Polynomial K →ₗ[K] K :=
    { toFun := fun p => p.sum fun j a => a * PowerSeries.coeff j (F 0)
      map_add' := fun p q => Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, smul_eq_mul, Polynomial.sum_def, Finset.mul_sum]
        rw [Finset.sum_subset (Polynomial.support_smul r p)]
        · exact Finset.sum_congr rfl fun j _ => by simp [Polynomial.coeff_smul, mul_assoc]
        · intro j _ hj
          simp only [Polynomial.mem_support_iff, not_not] at hj
          simp [hj] }
  have hφ_mon : ∀ j : ℕ, φ (Polynomial.X ^ j) = PowerSeries.coeff j (F 0) := fun j => by
    simp [φ, Polynomial.sum_monomial_index, Polynomial.X_pow_eq_monomial]
  have hφ_Xmul : ∀ (p : Polynomial K) (m : ℕ),
      PowerSeries.coeff m (PowerSeries.mk fun r => φ (Polynomial.X ^ r * p)) = φ (Polynomial.X ^ m * p) :=
    fun p m => PowerSeries.coeff_mk m _
  -- Generating series identity: S k = C (∏_{j<k} t j) * X^k * ∏_{j≤k} F j
  let S : ℕ → PowerSeries K := fun k => PowerSeries.mk fun r => φ (Polynomial.X ^ r * Q k)
  let prodF : ℕ → PowerSeries K := fun k => ∏ j ∈ Finset.range (k + 1), F j
  have hS : ∀ k : ℕ, S k = C (∏ j ∈ Finset.range k, t j) * X ^ k * prodF k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        ext r; simp [S, hQ0, hφ_mon, prodF]
      | 1 =>
        have hX : X * S 1 = S 0 * (1 - C (s 0) * X) - 1 := by
          ext r; cases r with
          | zero =>
            simp only [coeff_zero_eq_constantCoeff, map_mul, map_sub, constantCoeff_X,
              constantCoeff_one, constantCoeff_C, zero_mul, mul_zero, sub_zero,
              S, hQ0, mul_one]
            change 0 = φ (Polynomial.X ^ 0) - 1
            rw [hφ_mon, coeff_zero_eq_constantCoeff, hconst 0, sub_self]
          | succ m =>
            rw [coeff_succ_X_mul, PowerSeries.coeff_mk, hQ1,
              show Polynomial.X ^ m * (Polynomial.X - Polynomial.C (s 0)) =
                Polynomial.X ^ (m + 1) - s 0 • Polynomial.X ^ m by
                  simp [Polynomial.smul_eq_C_mul]; ring,
              map_sub, map_smul, hφ_mon, hφ_mon, smul_eq_mul]
            rw [show S 0 * (1 - C (s 0) * X) - 1 = S 0 - X * (C (s 0) * S 0) - 1 by ring]
            simp only [map_sub, coeff_one, if_neg (Nat.succ_ne_zero m), sub_zero,
              coeff_succ_X_mul, coeff_C_mul, S, hQ0, PowerSeries.coeff_mk, mul_one, hφ_mon]
        have hX' : X * S 1 = X * (C (t 0) * X * prodF 1) := by
          rw [hX]
          have hS0 : S 0 = F 0 := by ext r; simp [S, hQ0, hφ_mon]
          rw [hS0]
          have hj0 := hj 0
          simp only [prodF, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, map_mul]
          linear_combination hj0
        ext r
        have := congrArg (PowerSeries.coeff (r + 1)) hX'
        rw [coeff_succ_X_mul, coeff_succ_X_mul] at this
        simpa [pow_one, mul_assoc] using this
      | m + 2 =>
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        have hX : X * S (m + 2) = S (m + 1) * (1 - C (s (m + 1)) * X) - C (t m) * X * S m := by
          ext r; cases r with
          | zero =>
            have hc1 : PowerSeries.coeff 0 (S (m + 1)) = 0 := by
              rw [ih1, show C (∏ j ∈ Finset.range (m + 1), t j) * X ^ (m + 1) * prodF (m + 1) =
                X ^ (m + 1) * (C (∏ j ∈ Finset.range (m + 1), t j) * prodF (m + 1)) by ring,
                coeff_X_pow_mul']
              simp
            rw [congrFun coeff_zero_eq_constantCoeff (X * S (m + 2)),
              congrFun coeff_zero_eq_constantCoeff (S (m + 1) * (1 - C (s (m + 1)) * X) - C (t m) * X * S m)]
            simp only [map_mul, map_sub, constantCoeff_X, zero_mul, mul_zero, sub_zero]
            rw [← congrFun coeff_zero_eq_constantCoeff (S (m + 1)), hc1, zero_mul]
          | succ r' =>
            rw [coeff_succ_X_mul, PowerSeries.coeff_mk, hQrec m,
              show Polynomial.X ^ r' * ((Polynomial.X - Polynomial.C (s (m + 1))) * Q (m + 1) -
                  Polynomial.C (t m) * Q m) =
                Polynomial.X ^ (r' + 1) * Q (m + 1) - s (m + 1) • (Polynomial.X ^ r' * Q (m + 1)) -
                  t m • (Polynomial.X ^ r' * Q m) by
                simp [Polynomial.smul_eq_C_mul]; ring,
              map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            rw [show S (m + 1) * (1 - C (s (m + 1)) * X) - C (t m) * X * S m =
                S (m + 1) - X * (C (s (m + 1)) * S (m + 1)) - X * (C (t m) * S m) by ring]
            simp only [map_sub, coeff_succ_X_mul, coeff_C_mul, S, PowerSeries.coeff_mk]
        have hX' : X * S (m + 2) = X * (C (∏ j ∈ Finset.range (m + 2), t j) * X ^ (m + 2) * prodF (m + 2)) := by
          rw [hX, ih1, ih0, Finset.prod_range_succ t (m + 1)]
          have hp1 : prodF (m + 1) = prodF m * F (m + 1) := by
            simp only [prodF, Finset.prod_range_succ]
          have hp2 : prodF (m + 2) = prodF m * F (m + 1) * F (m + 2) := by
            simp only [prodF, Finset.prod_range_succ]
          rw [hp1, hp2, Finset.prod_range_succ t m]
          simp only [map_mul]
          have hstep : F (m + 1) * (1 - C (s (m + 1)) * X) - 1 =
              C (t (m + 1)) * X ^ 2 * F (m + 1) * F (m + 2) := by
            linear_combination hj (m + 1)
          calc C (∏ j ∈ Finset.range m, t j) * C (t m) * X ^ (m + 1) * (prodF m * F (m + 1)) *
                (1 - C (s (m + 1)) * X) -
                C (t m) * X * (C (∏ j ∈ Finset.range m, t j) * X ^ m * prodF m)
              = C (∏ j ∈ Finset.range m, t j) * C (t m) * X ^ (m + 1) * prodF m *
                  (F (m + 1) * (1 - C (s (m + 1)) * X) - 1) := by ring
            _ = C (∏ j ∈ Finset.range m, t j) * C (t m) * X ^ (m + 1) * prodF m *
                  (C (t (m + 1)) * X ^ 2 * F (m + 1) * F (m + 2)) := by rw [hstep]
            _ = X * (C (∏ j ∈ Finset.range m, t j) * C (t m) * C (t (m + 1)) * X ^ (m + 2) *
                  (prodF m * F (m + 1) * F (m + 2))) := by ring
        ext r
        have := congrArg (PowerSeries.coeff (r + 1)) hX'
        rw [coeff_succ_X_mul, coeff_succ_X_mul] at this
        exact this
  -- Monicity and degree of Q k
  have hQ_deg : ∀ k : ℕ, (Q k).Monic ∧ (Q k).natDegree = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [hQ0, Polynomial.monic_one]
      | 1 =>
        rw [hQ1]; exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
      | m + 2 =>
        have ⟨hm1, hd1⟩ := ih (m + 1) (by omega)
        have ⟨hm0, hd0⟩ := ih m (by omega)
        rw [hQrec m]
        have hlt : (Polynomial.C (t m) * Q m).degree <
            ((Polynomial.X - Polynomial.C (s (m + 1))) * Q (m + 1)).degree := by
          have hmA : ((Polynomial.X - Polynomial.C (s (m + 1))) * Q (m + 1)).Monic :=
            (Polynomial.monic_X_sub_C _).mul hm1
          rw [Polynomial.degree_eq_natDegree hmA.ne_zero,
            Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm1.ne_zero,
            Polynomial.natDegree_X_sub_C, hd1]
          calc (Polynomial.C (t m) * Q m).degree
              ≤ (Polynomial.C (t m)).degree + (Q m).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + (m : WithBot ℕ) := by
                gcongr
                · exact Polynomial.degree_C_le
                · rw [Polynomial.degree_eq_natDegree hm0.ne_zero, hd0]
            _ < ((1 + (m + 1) : ℕ) : WithBot ℕ) := by
                norm_cast; omega
        have hmA : ((Polynomial.X - Polynomial.C (s (m + 1))) * Q (m + 1)).Monic :=
          (Polynomial.monic_X_sub_C _).mul hm1
        have hnd : (Polynomial.C (t m) * Q m).natDegree <
            ((Polynomial.X - Polynomial.C (s (m + 1))) * Q (m + 1)).natDegree := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm1.ne_zero,
            Polynomial.natDegree_X_sub_C, hd1]
          calc (Polynomial.C (t m) * Q m).natDegree
              ≤ (Polynomial.C (t m)).natDegree + (Q m).natDegree := Polynomial.natDegree_mul_le
            _ = m := by simp [hd0]
            _ < 1 + (m + 1) := by omega
        refine ⟨hmA.sub_of_left hlt, ?_⟩
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnd,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hm1.ne_zero,
          Polynomial.natDegree_X_sub_C, hd1]; ring
  -- Orthogonality of Q k
  have hprodF_const : ∀ k : ℕ, constantCoeff (prodF k) = 1 := fun k => by
    simp only [prodF, map_prod]; exact Finset.prod_eq_one fun j _ => hconst j
  have horth : ∀ k r : ℕ, r < k → φ (Polynomial.X ^ r * Q k) = 0 := fun k r hlt => by
    have hc := congrArg (PowerSeries.coeff r) (hS k)
    rw [show S k = PowerSeries.mk fun j => φ (Polynomial.X ^ j * Q k) from rfl,
      PowerSeries.coeff_mk] at hc
    rw [hc, show C (∏ j ∈ Finset.range k, t j) * X ^ k * prodF k =
      X ^ k * (C (∏ j ∈ Finset.range k, t j) * prodF k) by ring, coeff_X_pow_mul']
    simp [Nat.not_le_of_lt hlt]
  have hdiag : ∀ k : ℕ, φ (Polynomial.X ^ k * Q k) = ∏ j ∈ Finset.range k, t j := fun k => by
    have hc := congrArg (PowerSeries.coeff k) (hS k)
    rw [show S k = PowerSeries.mk fun j => φ (Polynomial.X ^ j * Q k) from rfl,
      PowerSeries.coeff_mk] at hc
    rw [hc, show C (∏ j ∈ Finset.range k, t j) * X ^ k * prodF k =
      X ^ k * (C (∏ j ∈ Finset.range k, t j) * prodF k) by ring, coeff_X_pow_mul']
    simp [coeff_zero_eq_constantCoeff, hprodF_const k]
  have hφ_Q : ∀ i j : ℕ, φ (Q i * Q j) = if i = j then ∏ m ∈ Finset.range i, t m else 0 := by
    have hlt_zero : ∀ i j : ℕ, j < i → φ (Q i * Q j) = 0 := fun i j hji => by
      have ⟨_, hd⟩ := hQ_deg j
      rw [mul_comm, Polynomial.as_sum_range_C_mul_X_pow (Q j), hd, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show Polynomial.C ((Q j).coeff r) * Polynomial.X ^ r * Q i =
        (Q j).coeff r • (Polynomial.X ^ r * Q i) by simp [Polynomial.smul_eq_C_mul]; ring,
        map_smul, horth i r (by omega), smul_zero]
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [if_neg hij.ne, mul_comm]; exact hlt_zero j i hij
    · rw [if_pos rfl]
      have ⟨hm, hd⟩ := hQ_deg i
      have hQi : Q i = ∑ r ∈ Finset.range (i + 1), Polynomial.C ((Q i).coeff r) * Polynomial.X ^ r :=
        Polynomial.as_sum_range_C_mul_X_pow' (Q i) (n := i + 1) (by omega)
      nth_rw 1 [hQi]
      rw [Finset.sum_mul, map_sum,
        Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr => by
          rw [Finset.mem_range] at hr
          rw [show Polynomial.C ((Q i).coeff r) * Polynomial.X ^ r * Q i =
            (Q i).coeff r • (Polynomial.X ^ r * Q i) by simp [Polynomial.smul_eq_C_mul]; ring,
            map_smul, horth i r hr, smul_zero]), zero_add]
      have hlc : (Q i).coeff i = 1 := by
        have h1 : (Q i).coeff (Q i).natDegree = 1 := hm.coeff_natDegree
        rwa [hd] at h1
      rw [hlc, map_one, one_mul, hdiag i]
    · rw [if_neg hji.ne']; exact hlt_zero i j hji
  -- Lower unitriangular change of basis L * H * Lᵀ = D!
  let L : Matrix (Fin n) (Fin n) K := fun i j => (Q i.1).coeff j.1
  let H : Matrix (Fin n) (Fin n) K := fun i j => PowerSeries.coeff (i.1 + j.1) (F 0)
  have hL_tri : L.BlockTriangular OrderDual.toDual := fun i j h => by
    have hij : i.1 < j.1 := h
    have ⟨_, hd⟩ := hQ_deg i.1
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i j hij => by
      have ⟨_, hd⟩ := hQ_deg i.1
      have hlt : i.1 < j.1 := hij
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]
    exact Finset.prod_eq_one fun i _ => by
      have ⟨hm, hd⟩ := hQ_deg i.1
      change (Q i.1).coeff i.1 = 1
      have hlc : (Q i.1).coeff (Q i.1).natDegree = 1 := hm.coeff_natDegree
      rwa [hd] at hlc
  have hprod_mat : L * H * Lᵀ = Matrix.diagonal fun i : Fin n => ∏ m ∈ Finset.range i.1, t m := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, L, H]
    have hsum : ∑ k : Fin n, (∑ l : Fin n, (Q i.1).coeff l.1 * PowerSeries.coeff (l.1 + k.1) (F 0)) *
        (Q j.1).coeff k.1 = φ (Q i.1 * Q j.1) := by
      have ⟨_, hdi⟩ := hQ_deg i.1
      have ⟨_, hdj⟩ := hQ_deg j.1
      have hi_eq : Q i.1 = ∑ l : Fin n, Polynomial.C ((Q i.1).coeff l.1) * Polynomial.X ^ l.1 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => Polynomial.C ((Q i.1).coeff r) * Polynomial.X ^ r)]
        exact Polynomial.as_sum_range_C_mul_X_pow' (Q i.1) (n := n) (by omega)
      have hj_eq : Q j.1 = ∑ k : Fin n, Polynomial.C ((Q j.1).coeff k.1) * Polynomial.X ^ k.1 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => Polynomial.C ((Q j.1).coeff r) * Polynomial.X ^ r)]
        exact Polynomial.as_sum_range_C_mul_X_pow' (Q j.1) (n := n) (by omega)
      conv_rhs => rw [hi_eq, hj_eq]
      rw [Finset.sum_mul, map_sum]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show (Polynomial.C ((Q i.1).coeff l.1) * Polynomial.X ^ l.1) *
          (Polynomial.C ((Q j.1).coeff k.1) * Polynomial.X ^ k.1) =
          ((Q i.1).coeff l.1 * (Q j.1).coeff k.1) • Polynomial.X ^ (l.1 + k.1) by
          simp [Polynomial.smul_eq_C_mul, pow_add]; ring,
        map_smul, hφ_mon, smul_eq_mul]
      ring
    change (∑ k : Fin n, (∑ l : Fin n, (Q i.1).coeff l.1 * PowerSeries.coeff (l.1 + k.1) (F 0)) * (Q j.1).coeff k.1) = _
    rw [hsum, hφ_Q]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij]
  have hdet := congrArg Matrix.det hprod_mat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
    Matrix.det_diagonal] at hdet
  exact hdet

/-! ### Part 3: Master degree-(3, 2, 1) J-fraction Somos-4 theorem -/

private def masterAlpha {K : Type*} [CommRing K] (L : K) : K := L ^ 2

private def masterBeta {K : Type*} [CommRing K] (aa K2 L M : K) : K :=
  M ^ 2 + aa * L * M - K2 * L ^ 2

/-- Generic Somos-4 sequence of J-fraction coefficients generated by `(aa, K2, L, M)`. -/
private noncomputable def jSeq {K : Type*} [Field K] (aa K2 L : K) (t0 r0 : K) : ℕ → K × K
  | 0 => (t0, r0)
  | k + 1 =>
    let p := jSeq aa K2 L t0 r0 k
    let tn := K2 - p.1 - p.2 * (aa + p.2)
    (tn, (L - aa * tn) / tn - p.2)

private lemma master_jSeq_invariants {K : Type*} [Field K] (aa K2 L M t0 r_init r0 : K)
    (hi1 : t0 * (r_init + r0) = L - aa * t0)
    (hi2 : t0 * r_init * r0 = t0 ^ 2 - K2 * t0 + M)
    (hne : ∀ k : ℕ, (jSeq aa K2 L t0 r0 k).1 ≠ 0) :
    ∀ k : ℕ,
      let tk := (jSeq aa K2 L t0 r0 k).1
      let rk := (jSeq aa K2 L t0 r0 k).2
      let rp := if k = 0 then r_init else (jSeq aa K2 L t0 r0 (k - 1)).2
      tk * (rp + rk) = L - aa * tk ∧
      tk * rp * rk = tk ^ 2 - K2 * tk + M := by
  intro k
  induction k with
  | zero => exact ⟨hi1, hi2⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    set tk := (jSeq aa K2 L t0 r0 k).1
    set rk := (jSeq aa K2 L t0 r0 k).2
    set rp := if k = 0 then r_init else (jSeq aa K2 L t0 r0 (k - 1)).2
    have htk : tk ≠ 0 := hne k
    have htn_eq : (jSeq aa K2 L t0 r0 (k + 1)).1 = K2 - tk - rk * (aa + rk) := rfl
    set tn := (jSeq aa K2 L t0 r0 (k + 1)).1
    have htn : tn ≠ 0 := hne (k + 1)
    have hrn_eq : (jSeq aa K2 L t0 r0 (k + 1)).2 = (L - aa * tn) / tn - rk := rfl
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [hrn_eq]; field_simp [htn]; ring
    · rw [hrn_eq]
      have : tn * rk * ((L - aa * tn) / tn - rk) = rk * (L - aa * tn - tn * rk) := by
        field_simp [htn]
      rw [this]
      -- From h1, h2, htn_eq: rk * (L - aa * tn - tn * rk) - (tn^2 - K2 * tn + M) = 0!
      have hsub : rk * (L - aa * tk - tk * rk) - (tk ^ 2 - K2 * tk + M) = 0 := by
        have htrp : tk * rp = L - aa * tk - tk * rk := by linear_combination h1
        linear_combination -rk * htrp + h2
      have hfac : rk * (L - aa * tn - tn * rk) - (tn ^ 2 - K2 * tn + M) =
          rk * (L - aa * tk - tk * rk) - (tk ^ 2 - K2 * tk + M) := by
        rw [htn_eq]; ring
      linear_combination hfac + hsub

private lemma master_jSeq_somos4 {K : Type*} [Field K] (aa K2 L M t0 r_init r0 : K)
    (hi1 : t0 * (r_init + r0) = L - aa * t0)
    (hi2 : t0 * r_init * r0 = t0 ^ 2 - K2 * t0 + M)
    (hne : ∀ k : ℕ, (jSeq aa K2 L t0 r0 k).1 ≠ 0) (k : ℕ) :
    let T : ℕ → K := fun j => (jSeq aa K2 L t0 r0 j).1
    T k * T (k + 1) ^ 2 * T (k + 2) =
      masterAlpha L * T (k + 1) + masterBeta aa K2 L M := by
  have inv := master_jSeq_invariants aa K2 L M t0 r_init r0 hi1 hi2 hne (k + 1)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at inv
  rcases inv with ⟨h1, h2⟩
  set t := (jSeq aa K2 L t0 r0 (k + 1)).1
  set rp := (jSeq aa K2 L t0 r0 k).2
  set r := (jSeq aa K2 L t0 r0 (k + 1)).2
  have hprev : (jSeq aa K2 L t0 r0 k).1 = K2 - t - rp * (aa + rp) := by
    have ht1 : t = K2 - (jSeq aa K2 L t0 r0 k).1 - rp * (aa + rp) := rfl
    linear_combination ht1
  have hnext : (jSeq aa K2 L t0 r0 (k + 2)).1 = K2 - t - r * (aa + r) := rfl
  show (jSeq aa K2 L t0 r0 k).1 * t ^ 2 * (jSeq aa K2 L t0 r0 (k + 2)).1 =
    masterAlpha L * t + masterBeta aa K2 L M
  rw [hprev, hnext]
  set u := K2 - t
  have hsym : t ^ 2 * ((u - rp * (aa + rp)) * (u - r * (aa + r))) =
      (t * u) ^ 2 - u * ((t * (rp + r)) ^ 2 - 2 * t * (t * rp * r) + aa * t * (t * (rp + r))) +
      (t * rp * r) ^ 2 + aa * (t * rp * r) * (t * (rp + r)) + aa ^ 2 * t * (t * rp * r) := by
    ring
  calc (u - rp * (aa + rp)) * t ^ 2 * (u - r * (aa + r))
      = t ^ 2 * ((u - rp * (aa + rp)) * (u - r * (aa + r))) := by ring
    _ = (t * u) ^ 2 - u * ((t * (rp + r)) ^ 2 - 2 * t * (t * rp * r) + aa * t * (t * (rp + r))) +
          (t * rp * r) ^ 2 + aa * (t * rp * r) * (t * (rp + r)) + aa ^ 2 * t * (t * rp * r) := hsym
    _ = (t * u) ^ 2 - u * ((L - aa * t) ^ 2 - 2 * t * (t ^ 2 - K2 * t + M) + aa * t * (L - aa * t)) +
          (t ^ 2 - K2 * t + M) ^ 2 + aa * (t ^ 2 - K2 * t + M) * (L - aa * t) +
          aa ^ 2 * t * (t ^ 2 - K2 * t + M) := by rw [h1, h2]
    _ = masterAlpha L * t + masterBeta aa K2 L M := by
        simp only [u, masterAlpha, masterBeta]; ring

/-- Unique formal power series with constant term 1 solving the generic quadratic. -/
private lemma quad_ps_unique {R : Type*} [CommRing R] (A B C_p F G : PowerSeries R)
    (hB0 : constantCoeff B = 1) (hA0 : constantCoeff A = 0)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1)
    (hF : A * F ^ 2 - B * F + C_p = 0)
    (hG : A * G ^ 2 - B * G + C_p = 0) :
    F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, hF0, hG0]
    | succ m =>
      have hdiff : (F - G) * (B - A * (F + G)) = 0 := by linear_combination hG - hF
      have hunit : constantCoeff (B - A * (F + G)) = 1 := by simp [hB0, hA0]
      have hc := congrArg (PowerSeries.coeff (m + 1)) hdiff
      rw [map_zero, coeff_mul] at hc
      rw [Finset.sum_eq_single (m + 1, 0)] at hc
      · rw [coeff_zero_eq_constantCoeff, hunit, mul_one, map_sub] at hc
        exact sub_eq_zero.mp hc
      · intro p hp hne
        have hadd : p.1 + p.2 = m + 1 := (Finset.HasAntidiagonal.mem_antidiagonal).mp hp
        have hlt : p.1 < m + 1 := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [map_sub, ih p.1 hlt, sub_self, zero_mul]
      · intro h
        exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal).mpr (add_zero (m + 1))) h

/-- Construct the J-fraction chain of quadratic power series from `master_jSeq_invariants`. -/
private lemma master_jfrac_chain {K : Type*} [Field K] (aa K2 L M t0 r_init r0 : K)
    (hi1 : t0 * (r_init + r0) = L - aa * t0)
    (hi2 : t0 * r_init * r0 = t0 ^ 2 - K2 * t0 + M)
    (hne : ∀ k : ℕ, (jSeq aa K2 L t0 r0 k).1 ≠ 0)
    (F0 : PowerSeries K) (hF0_c : constantCoeff F0 = 1)
    (hF0_q : C t0 * X ^ 2 * (1 + C r_init * X) * F0 ^ 2 -
      (1 - C aa * X - C (K2 - 2 * t0) * X ^ 2) * F0 + (1 + C r0 * X) = 0) :
    ∃ F : ℕ → PowerSeries K, F 0 = F0 ∧
      (∀ k, constantCoeff (F k) = 1) ∧
      (∀ k, F k * (1 - C (aa + (jSeq aa K2 L t0 r0 k).2) * X -
        C (jSeq aa K2 L t0 r0 (k + 1)).1 * X ^ 2 * F (k + 1)) = 1) := by
  let T : ℕ → K := fun k => (jSeq aa K2 L t0 r0 k).1
  let R : ℕ → K := fun k => (jSeq aa K2 L t0 r0 k).2
  let Rp : ℕ → K := fun k => if k = 0 then r_init else R (k - 1)
  let s : ℕ → K := fun k => aa + R k
  let t : ℕ → K := fun k => T (k + 1)
  let A : ℕ → PowerSeries K := fun k => C (T k) * X ^ 2 * (1 + C (Rp k) * X)
  let B : ℕ → PowerSeries K := fun k => 1 - C aa * X - C (K2 - 2 * T k) * X ^ 2
  let Cp : ℕ → PowerSeries K := fun k => 1 + C (R k) * X
  let F : ℕ → PowerSeries K := fun k =>
    Nat.rec F0 (fun j Fj =>
      let G := (1 - C (s j) * X) * Fj - 1
      PowerSeries.mk fun m => PowerSeries.coeff (m + 2) (G * PowerSeries.invOfUnit Fj 1) * (t j)⁻¹) k
  have hF_step : ∀ k : ℕ,
      constantCoeff (F k) = 1 ∧
      A k * (F k) ^ 2 - B k * F k + Cp k = 0 ∧
      (∀ j < k, F j * (1 - C (s j) * X - C (t j) * X ^ 2 * F (j + 1)) = 1) := by
    intro k
    induction k with
    | zero => exact ⟨hF0_c, hF0_q, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih with ⟨hc, hqk, hprev⟩
      set Fk := F k
      set invF := PowerSeries.invOfUnit Fk 1
      have hmul : Fk * invF = 1 := PowerSeries.mul_invOfUnit Fk 1 (by simpa using hc)
      set W := (1 - C (s k) * X) * Fk - 1
      have hW_div : A k * Fk ^ 2 - B k * Fk + Cp k = 0 := hqk
      have hc0_W : PowerSeries.coeff 0 W = 0 := by simp [W, hc]
      have hc1_F : PowerSeries.coeff 1 Fk = s k := by
        have h1 := congrArg (PowerSeries.coeff 1) hqk
        dsimp only [A, B, Cp] at h1
        rw [show (1 - C aa * X - C (K2 - 2 * T k) * X ^ 2) * Fk =
            Fk - X * (C aa * Fk) - X ^ 2 * (C (K2 - 2 * T k) * Fk) by ring,
          show (1 + C (R k) * X) = 1 + X * C (R k) by ring,
          show C (T k) * X ^ 2 * (1 + C (Rp k) * X) * Fk ^ 2 =
            X ^ 2 * (C (T k) * (1 + C (Rp k) * X) * Fk ^ 2) by ring] at h1
        simp only [map_add, map_sub, map_zero, coeff_one, coeff_succ_X_mul, coeff_X_pow_mul',
          coeff_C_mul, coeff_zero_eq_constantCoeff, hc] at h1
        norm_num at h1
        simp only [s]; linear_combination -h1
      have hc1_W : PowerSeries.coeff 1 W = 0 := by
        simp only [W, map_sub, coeff_one, one_ne_zero, ↓reduceIte, sub_zero]
        rw [show (1 - C (s k) * X) * Fk = Fk - X * (C (s k) * Fk) by ring,
          map_sub, coeff_succ_X_mul, coeff_C_mul, hc1_F, coeff_zero_eq_constantCoeff, hc]
        ring
      have hW_inv_0 : PowerSeries.coeff 0 (W * invF) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul]
        have : constantCoeff W = 0 := by rwa [← coeff_zero_eq_constantCoeff]
        simp [this]
      have hW_inv_1 : PowerSeries.coeff 1 (W * invF) = 0 := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton]
        simp [hc0_W, hc1_W]
      have htk_ne : t k ≠ 0 := hne (k + 1)
      have hF_next_eq : C (t k) * X ^ 2 * F (k + 1) = W * invF := by
        ext m
        cases m with
        | zero => simp [hW_inv_0]
        | succ m' => cases m' with
          | zero =>
            rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            simp [hW_inv_1]
          | succ m'' =>
            rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            simp only [show 2 ≤ m'' + 1 + 1 by omega, ↓reduceIte, show m'' + 1 + 1 - 2 = m'' by omega]
            dsimp only [F]
            rw [PowerSeries.coeff_mk, mul_comm (PowerSeries.coeff (m'' + 2) (W * invF)) (t k)⁻¹,
              ← mul_assoc, mul_inv_cancel₀ htk_ne, one_mul]
      have hjk : Fk * (1 - C (s k) * X - C (t k) * X ^ 2 * F (k + 1)) = 1 := by
        calc Fk * (1 - C (s k) * X - C (t k) * X ^ 2 * F (k + 1))
            = Fk * (1 - C (s k) * X) - Fk * (W * invF) := by rw [hF_next_eq]; ring
          _ = Fk * (1 - C (s k) * X) - W * (Fk * invF) := by ring
          _ = Fk * (1 - C (s k) * X) - W := by rw [hmul, mul_one]
          _ = 1 := by simp only [W]; ring
      have invk := master_jSeq_invariants aa K2 L M t0 r_init r0 hi1 hi2 hne k
      rcases invk with ⟨hi1k, _⟩
      set D := 1 - C (s k) * X
      set F1 := F (k + 1)
      have hpol : C (t k) * X ^ 2 * (A (k + 1) * F1 ^ 2 - B (k + 1) * F1 + Cp (k + 1)) =
          A k - B k * (D - C (t k) * X ^ 2 * F1) + Cp k * (D - C (t k) * X ^ 2 * F1) ^ 2 := by
        have ht_def : t k = K2 - T k - R k * (aa + R k) := rfl
        have hinv1_k1 := (master_jSeq_invariants aa K2 L M t0 r_init r0 hi1 hi2 hne (k + 1)).1
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hinv1_k1
        have hs_def : s k = aa + R k := rfl
        have htr1 : t k * (R k + R (k + 1)) = L - aa * t k := hinv1_k1
        have htr0 : T k * (Rp k + R k) = L - aa * T k := hi1k
        have hc_F2 : C (t k) * A (k + 1) = C (t k) ^ 2 * X ^ 2 * Cp k := by
          simp only [A, Cp, Rp, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
        have hc_F1 : -C (t k) * B (k + 1) = C (t k) * (B k - 2 * Cp k * D) := by
          simp only [B, Cp, D, hs_def, map_add]
          have hcoef : C (K2 - 2 * t k) =
              -C (K2 - 2 * T k) + 2 * C (R k) * (C aa + C (R k)) := by
            have hq' : K2 - 2 * t k = -(K2 - 2 * T k) + 2 * R k * (aa + R k) := by
              rw [ht_def]; ring
            rw [hq']; simp [map_add, map_sub, map_mul, map_ofNat C 2]
          linear_combination C (t k) * X ^ 2 * hcoef
        have hc_F0 : C (t k) * X ^ 2 * Cp (k + 1) = A k - B k * D + Cp k * D ^ 2 := by
          simp only [A, B, Cp, D, hs_def, map_add]
          have hx2 : C (T k) + C (K2 - 2 * T k) - C aa * (C aa + C (R k)) +
              (C aa + C (R k)) ^ 2 - 2 * C (R k) * (C aa + C (R k)) = C (t k) := by
            rw [show t k = T k + (K2 - 2 * T k) - aa * (aa + R k) +
              (aa + R k) ^ 2 - 2 * R k * (aa + R k) by rw [ht_def]; ring]
            simp [map_add, map_sub, map_mul, map_pow, map_ofNat C 2]
          have hx3 : C (T k) * C (Rp k) - C (K2 - 2 * T k) * (C aa + C (R k)) +
              C (R k) * (C aa + C (R k)) ^ 2 = C (t k) * C (R (k + 1)) := by
            have hval : t k * R (k + 1) = T k * Rp k - (K2 - 2 * T k) * (aa + R k) +
                R k * (aa + R k) ^ 2 := by
              linear_combination htr1 - htr0 - (aa + R k) * ht_def
            rw [← map_mul C (t k) (R (k + 1)), hval]
            simp [map_add, map_sub, map_mul, map_pow, map_ofNat C 2]
          linear_combination -X ^ 2 * hx2 - X ^ 3 * hx3
        calc C (t k) * X ^ 2 * (A (k + 1) * F1 ^ 2 - B (k + 1) * F1 + Cp (k + 1))
            = (C (t k) * A (k + 1)) * X ^ 2 * F1 ^ 2 + (-C (t k) * B (k + 1)) * X ^ 2 * F1 +
              (C (t k) * X ^ 2 * Cp (k + 1)) := by ring
          _ = (C (t k) ^ 2 * X ^ 2 * Cp k) * X ^ 2 * F1 ^ 2 +
              (C (t k) * (B k - 2 * Cp k * D)) * X ^ 2 * F1 +
              (A k - B k * D + Cp k * D ^ 2) := by rw [hc_F2, hc_F1, hc_F0]
          _ = A k - B k * (D - C (t k) * X ^ 2 * F1) + Cp k * (D - C (t k) * X ^ 2 * F1) ^ 2 := by ring
      have hzero_mul : C (t k) * X ^ 2 * (A (k + 1) * F1 ^ 2 - B (k + 1) * F1 + Cp (k + 1)) = 0 := by
        rw [hpol]
        have heq_f : Fk * (D - C (t k) * X ^ 2 * F1) = 1 := hjk
        calc A k - B k * (D - C (t k) * X ^ 2 * F1) + Cp k * (D - C (t k) * X ^ 2 * F1) ^ 2
            = (A k * Fk ^ 2 - B k * Fk + Cp k) * (D - C (t k) * X ^ 2 * F1) ^ 2 := by
              linear_combination (A k - B k * (D - C (t k) * X ^ 2 * F1)) * (1 - heq_f) +
                (A k * Fk * (D - C (t k) * X ^ 2 * F1)) * (1 - heq_f)
          _ = 0 := by rw [hW_div, zero_mul]
      have hq_next : A (k + 1) * F1 ^ 2 - B (k + 1) * F1 + Cp (k + 1) = 0 := by
        ext m
        have := congrArg (PowerSeries.coeff (m + 2)) hzero_mul
        rw [map_zero, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at this
        simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega] at this
        exact (mul_eq_zero.mp this).resolve_left htk_ne
      have hc_next : constantCoeff F1 = 1 := by
        have := congrArg constantCoeff hq_next
        simp only [A, B, Cp, map_add, map_sub, map_mul, constantCoeff_one, constantCoeff_X,
          constantCoeff_C, map_pow, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul, sub_zero,
          add_zero, one_mul, map_zero] at this
        linear_combination -this
      exact ⟨hc_next, hq_next, fun j hj => by
        by_cases hje : j = k
        · subst hje; exact hjk
        · exact hprev j (by omega)⟩
  exact ⟨F, rfl, fun k => (hF_step k).1, fun k => (hF_step (k + 1)).2.2 k (by omega)⟩

private lemma master_jfrac_hankel_somos4 {K : Type*} [Field K] (aa K2 L M t0 r_init r0 : K)
    (hi1 : t0 * (r_init + r0) = L - aa * t0)
    (hi2 : t0 * r_init * r0 = t0 ^ 2 - K2 * t0 + M)
    (hne : ∀ k : ℕ, (jSeq aa K2 L t0 r0 k).1 ≠ 0)
    (F0 : PowerSeries K) (hF0_c : constantCoeff F0 = 1)
    (hF0_q : C t0 * X ^ 2 * (1 + C r_init * X) * F0 ^ 2 -
      (1 - C aa * X - C (K2 - 2 * t0) * X ^ 2) * F0 + (1 + C r0 * X) = 0)
    (n : ℕ) :
    hankelDet F0 (n + 4) * hankelDet F0 n =
      masterAlpha L * hankelDet F0 (n + 3) * hankelDet F0 (n + 1) +
      masterBeta aa K2 L M * hankelDet F0 (n + 2) ^ 2 := by
  obtain ⟨F, hF0_eq, hFc, hFj⟩ := master_jfrac_chain aa K2 L M t0 r_init r0 hi1 hi2 hne F0 hF0_c hF0_q
  let T : ℕ → K := fun k => (jSeq aa K2 L t0 r0 k).1
  let s : ℕ → K := fun k => aa + (jSeq aa K2 L t0 r0 k).2
  let t : ℕ → K := fun k => T (k + 1)
  have hH : ∀ m : ℕ, hankelDet F0 m = ∏ i : Fin m, ∏ j ∈ Finset.range i.1, t j := fun m => by
    rw [← hF0_eq]; exact heilermann F s t hFc hFj m
  rw [hH (n + 4), hH n, hH (n + 3), hH (n + 1), hH (n + 2)]
  have hpeel : ∀ m : ℕ, (∏ i : Fin (m + 1), ∏ j ∈ Finset.range i.1, t j) =
      (∏ i : Fin m, ∏ j ∈ Finset.range i.1, t j) * ∏ j ∈ Finset.range m, t j := fun m => by
    rw [Fin.prod_univ_castSucc]; rfl
  set Hn := ∏ i : Fin n, ∏ j ∈ Finset.range i.1, t j
  set P0 := ∏ j ∈ Finset.range n, t j
  have h1 : (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.1, t j) = Hn * P0 := hpeel n
  have h2 : (∏ i : Fin (n + 2), ∏ j ∈ Finset.range i.1, t j) = Hn * P0 * (P0 * t n) := by
    rw [hpeel (n + 1), h1, Finset.prod_range_succ]
  have h3 : (∏ i : Fin (n + 3), ∏ j ∈ Finset.range i.1, t j) =
      Hn * P0 * (P0 * t n) * (P0 * t n * t (n + 1)) := by
    rw [hpeel (n + 2), h2, Finset.prod_range_succ, Finset.prod_range_succ]
  have h4 : (∏ i : Fin (n + 4), ∏ j ∈ Finset.range i.1, t j) =
      Hn * P0 * (P0 * t n) * (P0 * t n * t (n + 1)) * (P0 * t n * t (n + 1) * t (n + 2)) := by
    rw [hpeel (n + 3), h3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  rw [h4, h3, h2, h1]
  have hsomos := master_jSeq_somos4 aa K2 L M t0 r_init r0 hi1 hi2 hne (n + 1)
  simp only [t, T] at hsomos ⊢
  linear_combination (Hn ^ 2 * P0 ^ 4 * t n ^ 2) * hsomos

/-! ### Part 4: Universal nonvanishing via `ZMod 2` fixed point and specialization -/

private abbrev MvZ := MvPolynomial (Fin 4) ℤ
private abbrev FracZ := FractionRing MvZ

private noncomputable def evalMod2 (v : Fin 4 → ZMod 2) : MvZ →+* ZMod 2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) v

private lemma eval_ne_zero_of_mod2 (v : Fin 4 → ZMod 2) {p : MvZ} (h : evalMod2 v p = 1) :
    algebraMap MvZ FracZ p ≠ 0 := by
  intro hz
  have hp0 : p = 0 := IsFractionRing.injective MvZ FracZ (by simpa using hz)
  rw [hp0, map_zero] at h
  exact zero_ne_one h

private lemma jSeq_ne_zero_of_mod2 (v : Fin 4 → ZMod 2)
    (aa K2 L : MvZ) (pt0 qt0 pr0 qr0 : MvZ)
    (haa : evalMod2 v aa = 0) (hK2 : evalMod2 v K2 = 1) (hL : evalMod2 v L = 0)
    (hpt0 : evalMod2 v pt0 = 1) (hqt0 : evalMod2 v qt0 = 1)
    (hpr0 : evalMod2 v pr0 = 1) (hqr0 : evalMod2 v qr0 = 1) :
    ∀ k : ℕ, (jSeq (algebraMap MvZ FracZ aa) (algebraMap MvZ FracZ K2) (algebraMap MvZ FracZ L)
      (algebraMap MvZ FracZ pt0 / algebraMap MvZ FracZ qt0)
      (algebraMap MvZ FracZ pr0 / algebraMap MvZ FracZ qr0) k).1 ≠ 0 := by
  let ι := algebraMap MvZ FracZ
  have hrec : ∀ k : ℕ, ∃ pt qt pr qr : MvZ,
      evalMod2 v pt = 1 ∧ evalMod2 v qt = 1 ∧ evalMod2 v pr = 1 ∧ evalMod2 v qr = 1 ∧
      (jSeq (ι aa) (ι K2) (ι L) (ι pt0 / ι qt0) (ι pr0 / ι qr0) k).1 = ι pt / ι qt ∧
      (jSeq (ι aa) (ι K2) (ι L) (ι pt0 / ι qt0) (ι pr0 / ι qr0) k).2 = ι pr / ι qr := by
    intro k
    induction k with
    | zero => exact ⟨pt0, qt0, pr0, qr0, hpt0, hqt0, hpr0, hqr0, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨pt, qt, pr, qr, hpt, hqt, hpr, hqr, htk, hrk⟩
      let pt' : MvZ := K2 * qt * qr ^ 2 - pt * qr ^ 2 - qt * pr * (aa * qr + pr)
      let qt' : MvZ := qt * qr ^ 2
      let pr' : MvZ := (L * qt' - aa * pt') * qr - pt' * pr
      let qr' : MvZ := pt' * qr
      have hpt' : evalMod2 v pt' = 1 := by
        simp only [pt', map_sub, map_mul, map_add, map_pow, hK2, hqt, hqr, hpt, hpr, haa]; decide
      have hqt' : evalMod2 v qt' = 1 := by
        simp only [qt', map_mul, map_pow, hqt, hqr]; decide
      have hpr' : evalMod2 v pr' = 1 := by
        simp only [pr', map_sub, map_mul, hL, hqt', haa, hpt', hqr, hpr]; decide
      have hqr' : evalMod2 v qr' = 1 := by
        simp only [qr', map_mul, hpt', hqr]; decide
      have hqtn : ι qt ≠ 0 := eval_ne_zero_of_mod2 v hqt
      have hqrn : ι qr ≠ 0 := eval_ne_zero_of_mod2 v hqr
      have hptn' : ι pt' ≠ 0 := eval_ne_zero_of_mod2 v hpt'
      have hqtn' : ι qt' ≠ 0 := eval_ne_zero_of_mod2 v hqt'
      have hqrn' : ι qr' ≠ 0 := eval_ne_zero_of_mod2 v hqr'
      have htn_eq : (jSeq (ι aa) (ι K2) (ι L) (ι pt0 / ι qt0) (ι pr0 / ι qr0) (k + 1)).1 =
          ι pt' / ι qt' := by
        change ι K2 - (jSeq _ _ _ _ _ k).1 - (jSeq _ _ _ _ _ k).2 * (ι aa + (jSeq _ _ _ _ _ k).2) = _
        rw [htk, hrk]
        simp only [pt', qt', map_sub, map_mul, map_add, map_pow]
        field_simp [hqtn, hqrn]
      have hrn_eq : (jSeq (ι aa) (ι K2) (ι L) (ι pt0 / ι qt0) (ι pr0 / ι qr0) (k + 1)).2 =
          ι pr' / ι qr' := by
        change (ι L - ι aa * (jSeq _ _ _ _ _ (k + 1)).1) / (jSeq _ _ _ _ _ (k + 1)).1 -
          (jSeq _ _ _ _ _ k).2 = _
        rw [htn_eq, hrk]
        simp only [pr', qr', map_sub, map_mul]
        field_simp [hptn', hqtn', hqrn]
      exact ⟨pt', qt', pr', qr', hpt', hqt', hpr', hqr', htn_eq, hrn_eq⟩
  intro k
  rcases hrec k with ⟨pt, qt, _, _, hpt, hqt, _, _, htk, _⟩
  rw [htk]
  exact div_ne_zero (eval_ne_zero_of_mod2 v hpt) (eval_ne_zero_of_mod2 v hqt)

private lemma rGR_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c d : R) :
    (rGR a b c d).map φ = rGR (φ a) (φ b) (φ c) (φ d) := by
  have h1 : (denR a c).map φ = denR (φ a) (φ c) := by
    simp [denR, map_sub, map_mul, map_pow]
  have hq1 : (C (φ b) + C (φ d) * X) * X ^ 2 * ((rGR a b c d).map φ) ^ 2 -
      denR (φ a) (φ c) * (rGR a b c d).map φ + (1 + X) = 0 := by
    have h := congrArg (PowerSeries.map φ) (rGR_quad a b c d)
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_C, h1] at h
    linear_combination -h
  have hq2 : (C (φ b) + C (φ d) * X) * X ^ 2 * (rGR (φ a) (φ b) (φ c) (φ d)) ^ 2 -
      denR (φ a) (φ c) * rGR (φ a) (φ b) (φ c) (φ d) + (1 + X) = 0 := by
    linear_combination -(rGR_quad (φ a) (φ b) (φ c) (φ d))
  exact quad_ps_unique ((C (φ b) + C (φ d) * X) * X ^ 2) (denR (φ a) (φ c)) (1 + X)
    ((rGR a b c d).map φ) (rGR (φ a) (φ b) (φ c) (φ d))
    (by simp [denR]) (by simp)
    (by rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, rGR_const, map_one])
    (rGR_const _ _ _ _) hq1 hq2

private lemma rG2R_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c d : R) :
    (rG2R a b c d).map φ = rG2R (φ a) (φ b) (φ c) (φ d) := by
  have h1 : (denR a c).map φ = denR (φ a) (φ c) := by
    simp [denR, map_sub, map_mul, map_pow]
  have hq1 : X * (1 + C (φ b) * X + C (φ d) * X ^ 2) * ((rG2R a b c d).map φ) ^ 2 -
      denR (φ a) (φ c) * (rG2R a b c d).map φ + (1 + X) = 0 := by
    have h := congrArg (PowerSeries.map φ) (rG2R_quad a b c d)
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_C, h1] at h
    linear_combination -h
  have hq2 : X * (1 + C (φ b) * X + C (φ d) * X ^ 2) * (rG2R (φ a) (φ b) (φ c) (φ d)) ^ 2 -
      denR (φ a) (φ c) * rG2R (φ a) (φ b) (φ c) (φ d) + (1 + X) = 0 := by
    linear_combination -(rG2R_quad (φ a) (φ b) (φ c) (φ d))
  exact quad_ps_unique (X * (1 + C (φ b) * X + C (φ d) * X ^ 2)) (denR (φ a) (φ c)) (1 + X)
    ((rG2R a b c d).map φ) (rG2R (φ a) (φ b) (φ c) (φ d))
    (by simp [denR]) (by simp)
    (by rw [← coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff, rG2R_const, map_one])
    (rG2R_const _ _ _ _) hq1 hq2

private lemma hankelDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) (n : ℕ) :
    hankelDet (f.map φ) n = φ (hankelDet f n) := by
  unfold hankelDet
  rw [show (fun i j : Fin n => PowerSeries.coeff (i.1 + j.1) (f.map φ)) =
      φ.mapMatrix (fun i j : Fin n => PowerSeries.coeff (i.1 + j.1) f) by
    ext i j; exact PowerSeries.coeff_map φ (i.1 + j.1) f]
  exact (φ.map_det _).symm

private lemma conj1_all {R : Type*} [CommRing R] (a b c d : R) (n : ℕ) :
    hankelDet (rGR a b c d) (n + 4) * hankelDet (rGR a b c d) n =
      alpha1 a b d * hankelDet (rGR a b c d) (n + 3) * hankelDet (rGR a b c d) (n + 1) +
      beta1 a b c d * hankelDet (rGR a b c d) (n + 2) ^ 2 := by
  let aM : MvZ := MvPolynomial.X 0
  let bM : MvZ := MvPolynomial.X 1
  let cM : MvZ := MvPolynomial.X 2
  let dM : MvZ := MvPolynomial.X 3
  let ι := algebraMap MvZ FracZ
  have hfrac :
      hankelDet (rGR (ι aM) (ι bM) (ι cM) (ι dM)) (n + 4) *
        hankelDet (rGR (ι aM) (ι bM) (ι cM) (ι dM)) n =
      alpha1 (ι aM) (ι bM) (ι dM) *
        hankelDet (rGR (ι aM) (ι bM) (ι cM) (ι dM)) (n + 3) *
        hankelDet (rGR (ι aM) (ι bM) (ι cM) (ι dM)) (n + 1) +
      beta1 (ι aM) (ι bM) (ι cM) (ι dM) *
        hankelDet (rGR (ι aM) (ι bM) (ι cM) (ι dM)) (n + 2) ^ 2 := by
    let v : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
    have hne := jSeq_ne_zero_of_mod2 v aM (cM + 2 * bM) (bM + dM + aM * bM) bM 1 bM bM
      (by simp [evalMod2, aM, v])
      (by simp [evalMod2, bM, cM, v]; decide)
      (by simp [evalMod2, aM, bM, dM, v]; decide)
      (by simp [evalMod2, bM, v])
      (by simp [evalMod2])
      (by simp [evalMod2, bM, v])
      (by simp [evalMod2, bM, v])
    have hbm : ι bM ≠ 0 := eval_ne_zero_of_mod2 v (by simp [evalMod2, bM, v])
    have hq : C (ι bM) * X ^ 2 * (1 + C (ι dM / ι bM) * X) * (rGR (ι aM) (ι bM) (ι cM) (ι dM)) ^ 2 -
        (1 - C (ι aM) * X - C (ι (cM + 2 * bM) - 2 * ι bM) * X ^ 2) * rGR (ι aM) (ι bM) (ι cM) (ι dM) +
        (1 + C (1 : FracZ) * X) = 0 := by
      have hr := rGR_quad (ι aM) (ι bM) (ι cM) (ι dM)
      have hc1 : C (ι bM) * C (ι dM / ι bM) = C (ι dM) := by
        rw [← map_mul, mul_div_cancel₀ _ hbm]
      have hc2 : ι (cM + 2 * bM) - 2 * ι bM = ι cM := by
        simp only [map_add, map_mul, show ι (2 : MvZ) = 2 from map_ofNat ι 2]; ring
      simp only [denR, map_one, one_mul] at hr ⊢
      rw [hc2]
      linear_combination -hr + (X ^ 3 * (rGR (ι aM) (ι bM) (ι cM) (ι dM)) ^ 2) * hc1
    simp only [map_one, div_one] at hne
    have hms := master_jfrac_hankel_somos4 (ι aM) (ι (cM + 2 * bM)) (ι (bM + dM + aM * bM))
      (ι (bM ^ 2 + bM * cM + dM)) (ι bM) (ι dM / ι bM) (1 : FracZ)
      (by simp only [map_add, map_mul]; field_simp [hbm]; ring)
      (by simp only [map_add, map_mul, map_pow, show ι (2 : MvZ) = 2 from map_ofNat ι 2]; field_simp [hbm]; ring)
      (by
        change ∀ k, (jSeq (ι aM) (ι (cM + 2 * bM)) (ι (bM + dM + aM * bM)) (ι bM) (ι bM / ι bM) k).1 ≠ 0 at hne
        rwa [div_self hbm] at hne) (rGR (ι aM) (ι bM) (ι cM) (ι dM)) (rGR_const _ _ _ _)
      (by simpa [map_one] using hq) n
    have ha : masterAlpha (ι (bM + dM + aM * bM)) = alpha1 (ι aM) (ι bM) (ι dM) := by
      simp only [masterAlpha, alpha1, map_add, map_mul]; ring
    have hb : masterBeta (ι aM) (ι (cM + 2 * bM)) (ι (bM + dM + aM * bM)) (ι (bM ^ 2 + bM * cM + dM)) =
        beta1 (ι aM) (ι bM) (ι cM) (ι dM) := by
      simp only [masterBeta, beta1, map_add, map_mul, map_pow, show ι (2 : MvZ) = 2 from map_ofNat ι 2]; ring
    rwa [ha, hb] at hms
  have hmv :
      hankelDet (rGR aM bM cM dM) (n + 4) * hankelDet (rGR aM bM cM dM) n =
      alpha1 aM bM dM * hankelDet (rGR aM bM cM dM) (n + 3) * hankelDet (rGR aM bM cM dM) (n + 1) +
      beta1 aM bM cM dM * hankelDet (rGR aM bM cM dM) (n + 2) ^ 2 := by
    apply IsFractionRing.injective MvZ FracZ
    change ι _ = ι _
    simp only [map_mul, map_add, map_pow, ← hankelDet_map ι, rGR_map ι]
    rw [show ι (alpha1 aM bM dM) = alpha1 (ι aM) (ι bM) (ι dM) by
          simp only [alpha1, map_pow, map_add, map_mul],
        show ι (beta1 aM bM cM dM) = beta1 (ι aM) (ι bM) (ι cM) (ι dM) by
          simp only [beta1, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]]
    exact hfrac
  let ev : MvZ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, c, d]
  have hev := congrArg ev hmv
  simp only [map_mul, map_add, map_pow, ← hankelDet_map ev, rGR_map ev] at hev
  rw [show ev (alpha1 aM bM dM) = alpha1 (ev aM) (ev bM) (ev dM) by
        simp only [alpha1, map_pow, map_add, map_mul],
      show ev (beta1 aM bM cM dM) = beta1 (ev aM) (ev bM) (ev cM) (ev dM) by
        simp only [beta1, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]] at hev
  rw [show ev aM = a from MvPolynomial.eval₂Hom_X' _ _ 0,
      show ev bM = b from MvPolynomial.eval₂Hom_X' _ _ 1,
      show ev cM = c from MvPolynomial.eval₂Hom_X' _ _ 2,
      show ev dM = d from MvPolynomial.eval₂Hom_X' _ _ 3] at hev
  exact hev

private lemma conj2_all {R : Type*} [CommRing R] (a b c d : R) (n : ℕ) :
    hankelDet (rG2R a b c d) (n + 4) * hankelDet (rG2R a b c d) n =
      alpha2 a b c d * hankelDet (rG2R a b c d) (n + 3) * hankelDet (rG2R a b c d) (n + 1) +
      beta2 a b c d * hankelDet (rG2R a b c d) (n + 2) ^ 2 := by
  let aM : MvZ := MvPolynomial.X 0
  let bM : MvZ := MvPolynomial.X 1
  let cM : MvZ := MvPolynomial.X 2
  let dM : MvZ := MvPolynomial.X 3
  let ι := algebraMap MvZ FracZ
  have hfrac :
      hankelDet (rG2R (ι aM) (ι bM) (ι cM) (ι dM)) (n + 4) *
        hankelDet (rG2R (ι aM) (ι bM) (ι cM) (ι dM)) n =
      alpha2 (ι aM) (ι bM) (ι cM) (ι dM) *
        hankelDet (rG2R (ι aM) (ι bM) (ι cM) (ι dM)) (n + 3) *
        hankelDet (rG2R (ι aM) (ι bM) (ι cM) (ι dM)) (n + 1) +
      beta2 (ι aM) (ι bM) (ι cM) (ι dM) *
        hankelDet (rG2R (ι aM) (ι bM) (ι cM) (ι dM)) (n + 2) ^ 2 := by
    let v : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    let aaM : MvZ := aM + 2
    let K2M : MvZ := 2 * aM + 2 * bM + cM + 4
    let LM : MvZ := aM ^ 2 + aM * bM + 4 * aM + 3 * bM + cM + dM + 4
    let MM : MvZ := aM ^ 2 + 2 * aM * bM + aM * cM + 4 * aM + bM ^ 2 + bM * cM + 4 * bM + 2 * cM + dM + 4
    let t0M : MvZ := bM + cM
    let c3M : MvZ := dM - cM * (aM + 2) + (aM + 2) ^ 2
    have hne := jSeq_ne_zero_of_mod2 v aaM K2M LM t0M 1 c3M t0M
      (by simp [evalMod2, aaM, aM, v]; decide)
      (by simp [evalMod2, K2M, aM, bM, cM, v]; decide)
      (by simp [evalMod2, LM, aM, bM, cM, dM, v]; decide)
      (by simp [evalMod2, t0M, bM, cM, v])
      (by simp [evalMod2])
      (by simp [evalMod2, c3M, aM, cM, dM, v])
      (by simp [evalMod2, t0M, bM, cM, v])
    have ht0 : ι t0M ≠ 0 := eval_ne_zero_of_mod2 v (by simp [evalMod2, t0M, bM, cM, v])
    -- Step 0: G₂ = 1 / (1 - (a+2) X - t0 X^2 F1)!
    set G2 := rG2R (ι aM) (ι bM) (ι cM) (ι dM)
    have hG2_0 : constantCoeff G2 = 1 := rG2R_const _ _ _ _
    set invG2 := PowerSeries.invOfUnit G2 1
    have hmulG : G2 * invG2 = 1 := PowerSeries.mul_invOfUnit G2 1 (by simpa using rG2R_const _ _ _ _)
    set s0 : FracZ := ι (aM + 2)
    set t0 : FracZ := ι t0M
    set r1 : FracZ := ι c3M / ι t0M
    set W0 := (1 - C s0 * X) * G2 - 1
    have hc1_G2 : PowerSeries.coeff 1 G2 = s0 := by
      have h1 := congrArg (PowerSeries.coeff 1) (rG2R_quad (ι aM) (ι bM) (ι cM) (ι dM))
      dsimp only [denR] at h1
      rw [show (1 - C (ι aM) * X - C (ι cM) * X ^ 2) * G2 =
          G2 - X * (C (ι aM) * G2) - X ^ 2 * (C (ι cM) * G2) by ring,
        show X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) * G2 ^ 2 =
          X * ((1 + C (ι bM) * X + C (ι dM) * X ^ 2) * G2 ^ 2) by ring] at h1
      simp only [map_add, map_sub, coeff_one, coeff_X, coeff_succ_X_mul, coeff_X_pow_mul',
        coeff_C_mul, coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_one,
        constantCoeff_C, constantCoeff_X, hG2_0] at h1
      norm_num at h1
      simp only [s0, map_add, show ι (2 : MvZ) = 2 from map_ofNat ι 2]; linear_combination h1
    have hc0_W0 : PowerSeries.coeff 0 W0 = 0 := by simp [W0, hG2_0]
    have hc1_W0 : PowerSeries.coeff 1 W0 = 0 := by
      simp only [W0, map_sub, coeff_one, one_ne_zero, ↓reduceIte, sub_zero]
      rw [show (1 - C s0 * X) * G2 = G2 - X * (C s0 * G2) by ring,
        map_sub, coeff_succ_X_mul, coeff_C_mul, hc1_G2, coeff_zero_eq_constantCoeff, rG2R_const]
      ring
    have hW0_0 : PowerSeries.coeff 0 (W0 * invG2) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul]
      have : constantCoeff W0 = 0 := by rwa [← coeff_zero_eq_constantCoeff]
      simp [this]
    have hW0_1 : PowerSeries.coeff 1 (W0 * invG2) = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
      simp [hc0_W0, hc1_W0]
    let F1 : PowerSeries FracZ := PowerSeries.mk fun m => PowerSeries.coeff (m + 2) (W0 * invG2) * t0⁻¹
    have hF1_rel : C t0 * X ^ 2 * F1 = W0 * invG2 := by
      ext m; cases m with
      | zero => simp [hW0_0]
      | succ m' => cases m' with
        | zero =>
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp [hW0_1]
        | succ m'' =>
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp only [show 2 ≤ m'' + 1 + 1 by omega, ↓reduceIte, show m'' + 1 + 1 - 2 = m'' by omega]
          dsimp only [F1]
          rw [PowerSeries.coeff_mk, mul_comm _ t0⁻¹, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    have hj0 : G2 * (1 - C s0 * X - C t0 * X ^ 2 * F1) = 1 := by
      calc G2 * (1 - C s0 * X - C t0 * X ^ 2 * F1)
          = G2 * (1 - C s0 * X) - W0 * (G2 * invG2) := by rw [hF1_rel]; ring
        _ = G2 * (1 - C s0 * X) - W0 := by rw [hmulG, mul_one]
        _ = 1 := by simp only [W0]; ring
    have hF1_q : C t0 * X ^ 2 * (1 + C (1 : FracZ) * X) * F1 ^ 2 -
        (1 - C (ι aaM) * X - C (ι K2M - 2 * t0) * X ^ 2) * F1 + (1 + C r1 * X) = 0 := by
      set D0 := 1 - C s0 * X
      have hpol : C t0 * X ^ 2 *
          (C t0 * X ^ 2 * (1 + C (1 : FracZ) * X) * F1 ^ 2 -
           (1 - C (ι aaM) * X - C (ι K2M - 2 * t0) * X ^ 2) * F1 + (1 + C r1 * X)) =
          X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) -
          denR (ι aM) (ι cM) * (D0 - C t0 * X ^ 2 * F1) +
          (1 + X) * (D0 - C t0 * X ^ 2 * F1) ^ 2 := by
        have h1 : ι K2M - 2 * t0 = 2 * ι aM - ι cM + 4 := by
          simp only [K2M, t0, t0M, map_add, map_mul, map_ofNat]; ring
        have h2 : t0 * r1 = ι c3M := mul_div_cancel₀ _ ht0
        have h3 : ι t0M = ι bM + ι cM := by simp [t0M]
        have h4 : ι c3M = ι dM - ι cM * (ι aM + 2) + (ι aM + 2) ^ 2 := by
          simp [c3M, map_add, map_sub, map_mul, map_pow, map_ofNat ι]
        simp only [denR, D0, s0, aaM, map_add, map_sub, map_mul, map_one, map_ofNat, h1]
        have hC_t0 : C t0 = C (ι bM) + C (ι cM) := by rw [← map_add, ← h3]
        have hC_r1 : C t0 * C r1 = C (ι dM) - C (ι cM) * (C (ι aM) + 2) + (C (ι aM) + 2) ^ 2 := by
          rw [← map_mul, h2, h4]; simp [map_add, map_sub, map_mul, map_pow, map_ofNat C 2]
        linear_combination X ^ 2 * hC_t0 + X ^ 3 * hC_r1
      have hzero : C t0 * X ^ 2 *
          (C t0 * X ^ 2 * (1 + C (1 : FracZ) * X) * F1 ^ 2 -
           (1 - C (ι aaM) * X - C (ι K2M - 2 * t0) * X ^ 2) * F1 + (1 + C r1 * X)) = 0 := by
        rw [hpol]
        have hqG := rG2R_quad (ι aM) (ι bM) (ι cM) (ι dM)
        calc X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) -
              denR (ι aM) (ι cM) * (D0 - C t0 * X ^ 2 * F1) +
              (1 + X) * (D0 - C t0 * X ^ 2 * F1) ^ 2
            = (X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) * G2 ^ 2 -
                denR (ι aM) (ι cM) * G2 + (1 + X)) * (D0 - C t0 * X ^ 2 * F1) ^ 2 := by
              linear_combination
                (X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) - denR (ι aM) (ι cM) * (D0 - C t0 * X ^ 2 * F1)) * (1 - hj0) +
                (X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) * G2 * (D0 - C t0 * X ^ 2 * F1)) * (1 - hj0)
          _ = 0 := by rw [show X * (1 + C (ι bM) * X + C (ι dM) * X ^ 2) * G2 ^ 2 -
              denR (ι aM) (ι cM) * G2 + (1 + X) = 0 by linear_combination -hqG, zero_mul]
      ext m
      have := congrArg (PowerSeries.coeff (m + 2)) hzero
      rw [map_zero, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at this
      simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega] at this
      exact (mul_eq_zero.mp this).resolve_left ht0
    have hF1_c : constantCoeff F1 = 1 := by
      have := congrArg constantCoeff hF1_q
      simp only [map_add, map_sub, map_mul, constantCoeff_one, constantCoeff_X, constantCoeff_C,
        map_pow, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero, one_mul,
        map_zero] at this
      linear_combination -this
    -- Apply master_jSeq_somos4 at k = n and Heilermann on the full chain F_full 0 = G2, F_full (k+1) = F_k!
    let T : ℕ → FracZ := fun k => (jSeq (ι aaM) (ι K2M) (ι LM) (ι t0M / ι 1) (ι c3M / ι t0M) k).1
    let R : ℕ → FracZ := fun k => (jSeq (ι aaM) (ι K2M) (ι LM) (ι t0M / ι 1) (ι c3M / ι t0M) k).2
    let sFull : ℕ → FracZ := fun k => if k = 0 then s0 else ι aaM + R (k - 1)
    let tFull : ℕ → FracZ := fun k => T k
    -- Actually easier: prove directly for G2 via `master_jSeq_somos4` at `n` using the helper chain starting at F1!
    -- For ANY m, `hankelDet G2 m = ∏ i : Fin m, ∏ j ∈ range i, T j`!
    -- Use the fact that `hankelDet G2 (m + 1) = t0 ^ m * hankelDet F1 m`? Check:
    --   H_G2(0) = 1, H_G2(1) = 1, H_G2(2) = T 0, H_G2(3) = T 0^2 * T 1, H_G2(4) = T 0^3 * T 1^2 * T 2!
    --   And H_F1(0) = 1, H_F1(1) = 1, H_F1(2) = T 1, H_F1(3) = T 1^2 * T 2!
    --   So H_G2(m + 1) = T 0 ^ m * H_F1 m!!
    have hi1_0 : (ι t0M / ι 1) * ((1 : FracZ) + (ι c3M / ι t0M)) = ι LM - ι aaM * (ι t0M / ι 1) := by
      have ht0' : ι bM + ι cM ≠ 0 := by simpa [t0, t0M] using ht0
      simp only [map_one, div_one, aaM, LM, t0M, c3M, map_add, map_sub, map_mul, map_pow, map_ofNat ι]
      field_simp [ht0']; ring
    have hi2_0 : (ι t0M / ι 1) * 1 * (ι c3M / ι t0M) = (ι t0M / ι 1) ^ 2 - ι K2M * (ι t0M / ι 1) + ι MM := by
      have ht0' : ι bM + ι cM ≠ 0 := by simpa [t0, t0M] using ht0
      simp only [map_one, div_one, K2M, MM, t0M, c3M, map_add, map_sub, map_mul, map_pow, map_ofNat ι]
      field_simp [ht0']; ring
    have hshift : ∀ m : ℕ, hankelDet G2 m = ∏ i : Fin m, ∏ j ∈ Finset.range i.1, T j := by
      simp only [map_one, div_one] at hne
      obtain ⟨Fch, hFch0, hFch_c, hFch_j⟩ := master_jfrac_chain
        (ι aaM) (ι K2M) (ι LM) (ι MM) t0 (1 : FracZ) r1
        (by simpa [map_one, div_one, t0, r1] using hi1_0)
        (by simpa [map_one, div_one, t0, r1] using hi2_0)
        hne F1 hF1_c hF1_q
      let Ffull : ℕ → PowerSeries FracZ
        | 0 => G2
        | k + 1 => Fch k
      intro m
      exact heilermann Ffull sFull tFull
        (fun k => by cases k with | zero => exact hG2_0 | succ k => exact hFch_c k)
        (fun k => by
          cases k with
          | zero =>
            dsimp only [Ffull, sFull, tFull, T, jSeq]
            rw [map_one, div_one, hFch0]
            exact hj0
          | succ k =>
            have hj' := hFch_j k
            simpa [Ffull, sFull, tFull, T, R, t0, r1, map_one, div_one] using hj') m
    rw [hshift (n + 4), hshift n, hshift (n + 3), hshift (n + 1), hshift (n + 2)]
    have hpeel : ∀ m : ℕ, (∏ i : Fin (m + 1), ∏ j ∈ Finset.range i.1, T j) =
        (∏ i : Fin m, ∏ j ∈ Finset.range i.1, T j) * ∏ j ∈ Finset.range m, T j := fun m => by
      rw [Fin.prod_univ_castSucc]; rfl
    set Hn := ∏ i : Fin n, ∏ j ∈ Finset.range i.1, T j
    set P0 := ∏ j ∈ Finset.range n, T j
    have h1 : (∏ i : Fin (n + 1), ∏ j ∈ Finset.range i.1, T j) = Hn * P0 := hpeel n
    have h2 : (∏ i : Fin (n + 2), ∏ j ∈ Finset.range i.1, T j) = Hn * P0 * (P0 * T n) := by
      rw [hpeel (n + 1), h1, Finset.prod_range_succ]
    have h3 : (∏ i : Fin (n + 3), ∏ j ∈ Finset.range i.1, T j) =
        Hn * P0 * (P0 * T n) * (P0 * T n * T (n + 1)) := by
      rw [hpeel (n + 2), h2, Finset.prod_range_succ, Finset.prod_range_succ]
    have h4 : (∏ i : Fin (n + 4), ∏ j ∈ Finset.range i.1, T j) =
        Hn * P0 * (P0 * T n) * (P0 * T n * T (n + 1)) * (P0 * T n * T (n + 1) * T (n + 2)) := by
      rw [hpeel (n + 3), h3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    rw [h4, h3, h2, h1]

    have hsomos := master_jSeq_somos4 (ι aaM) (ι K2M) (ι LM) (ι MM) (ι t0M / ι 1) 1 (ι c3M / ι t0M)
      hi1_0 hi2_0 hne n
    have ha : masterAlpha (ι LM) = alpha2 (ι aM) (ι bM) (ι cM) (ι dM) := by
      simp only [masterAlpha, alpha2, LM, map_add, map_mul, map_pow, map_ofNat]; ring
    have hb : masterBeta (ι aaM) (ι K2M) (ι LM) (ι MM) = beta2 (ι aM) (ι bM) (ι cM) (ι dM) := by
      simp only [masterBeta, beta2, aaM, K2M, LM, MM, map_add, map_sub, map_mul, map_pow, map_ofNat ι]; ring
    rw [ha, hb] at hsomos
    linear_combination (Hn ^ 2 * P0 ^ 4 * T n ^ 2) * hsomos
  have hmv :
      hankelDet (rG2R aM bM cM dM) (n + 4) * hankelDet (rG2R aM bM cM dM) n =
      alpha2 aM bM cM dM * hankelDet (rG2R aM bM cM dM) (n + 3) * hankelDet (rG2R aM bM cM dM) (n + 1) +
      beta2 aM bM cM dM * hankelDet (rG2R aM bM cM dM) (n + 2) ^ 2 := by
    apply IsFractionRing.injective MvZ FracZ
    change ι _ = ι _
    simp only [map_mul, map_add, map_pow, ← hankelDet_map ι, rG2R_map ι]
    rw [show ι (alpha2 aM bM cM dM) = alpha2 (ι aM) (ι bM) (ι cM) (ι dM) by
          simp only [alpha2, map_pow, map_add, map_mul, map_ofNat],
        show ι (beta2 aM bM cM dM) = beta2 (ι aM) (ι bM) (ι cM) (ι dM) by
          simp only [beta2, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]]
    exact hfrac
  let ev : MvZ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, c, d]
  have hev := congrArg ev hmv
  simp only [map_mul, map_add, map_pow, ← hankelDet_map ev, rG2R_map ev] at hev
  rw [show ev (alpha2 aM bM cM dM) = alpha2 (ev aM) (ev bM) (ev cM) (ev dM) by
        simp only [alpha2, map_pow, map_add, map_mul, map_ofNat],
      show ev (beta2 aM bM cM dM) = beta2 (ev aM) (ev bM) (ev cM) (ev dM) by
        simp only [beta2, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]] at hev
  rw [show ev aM = a from MvPolynomial.eval₂Hom_X' _ _ 0,
      show ev bM = b from MvPolynomial.eval₂Hom_X' _ _ 1,
      show ev cM = c from MvPolynomial.eval₂Hom_X' _ _ 2,
      show ev dM = d from MvPolynomial.eval₂Hom_X' _ _ 3] at hev
  exact hev

end OMA.P_arxiv_1912_01126_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126_c2.main :=
  ⟨OMA.P_arxiv_1912_01126_c2.bell_rG,
   OMA.P_arxiv_1912_01126_c2.bell_rG2,
   OMA.P_arxiv_1912_01126_c2.conj1_all,
   OMA.P_arxiv_1912_01126_c2.conj2_all⟩
