import OMAStatements.S_oeis_a350407_c2

-- Proof of oeis-a350407-c2: Peter Bala's OEIS A350407 supercongruence for all odd primes p != 5.
-- Credit: @tanaeem-moosa

namespace OMA.P_oeis_a350407_c2

open OMA.S_oeis_a350407_c2 Polynomial Finset

/-- For prime `p >= 3` and `m >= 2`, `padicValNat p (m!) <= m - 2`. -/
private lemma padicValNat_factorial_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ m : ℕ, 1 ≤ m → (p - 1) * padicValNat p m.factorial ≤ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hlt : m < p
    · have hnd : ¬ p ∣ m.factorial := by
        rw [hp.dvd_factorial]; omega
      simp [padicValNat.eq_zero_of_not_dvd hnd]
    · have hq_pos : 1 ≤ m / p := Nat.div_pos (by omega) hp.pos
      have hq_lt : m / p < m := Nat.div_lt_self (by omega) (by omega)
      have hstep : padicValNat p m.factorial = m / p + padicValNat p (m / p).factorial := by
        have h1 := padicValNat_factorial (p := p) (n := m) (b := m + 1)
          (Nat.log_lt_of_lt_pow (by omega) (by
            calc m < p ^ m := Nat.lt_pow_self (by omega)
              _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (by omega)))
        have h2 := padicValNat_factorial (p := p) (n := m / p) (b := m)
          (Nat.log_lt_of_lt_pow (by omega) (by
            calc m / p < m := hq_lt
              _ < p ^ m := Nat.lt_pow_self (by omega)))
        rw [h1, h2]
        have hIco : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), pow_one]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
        · intro i hi j hj hij; simp only [Finset.mem_Ico] at hi hj; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          congr 2; omega
      have hih := ih (m / p) hq_lt hq_pos
      have hpm : p * (m / p) ≤ m := Nat.mul_div_le m p
      have : (p - 1) * (m / p) + (m / p) = p * (m / p) := by
        rw [← Nat.add_one_mul]; congr 1; omega
      rw [hstep, Nat.mul_add]
      omega

private lemma dvd_choose_of_coprime {m k p e : ℕ}
    (hd : k * m.choose k = m * (m - 1).choose (k - 1))
    (hm : p ^ e ∣ m) (hcop : Nat.Coprime (p ^ e) k) :
    p ^ e ∣ m.choose k := by
  have hdvd : p ^ e ∣ k * m.choose k := by
    rw [hd]; exact dvd_mul_of_dvd_left hm _
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma choose_eq_mul_pred {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * m.choose k = m * (m - 1).choose (k - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases k with
    | zero => omega
    | succ k' =>
      simpa [Nat.add_comm, mul_comm] using (Nat.add_one_mul_choose_eq m' k').symm

/-- Exact factorial identity used in Jacobsthal's binomial congruence. -/
private lemma jacobsthal_id {A B m j : ℕ}
    (hm2 : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m) (hjB : j ≤ B) (hmB : m - j ≤ A - B) :
    m * (m - 1) * (m - 2).choose (j - 1) * (A.choose m * (A - m).choose (B - j)) =
      A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) * (A - B - 1).choose (m - j - 1) := by
  have hmA : m ≤ A := by omega
  have hBA : B ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hA1 : 1 ≤ A := by omega
  have hAB1 : 1 ≤ A - B := by omega
  have hsub1 : m - 2 - (j - 1) = m - j - 1 := by omega
  have hsub2 : A - m - (B - j) = A - B - (m - j) := by omega
  have hsub3 : (A - 1) - (B - 1) = A - B := by omega
  have hsub4 : (B - 1) - (j - 1) = B - j := by omega
  have hsub5 : (A - B - 1) - (m - j - 1) = A - B - (m - j) := by omega
  have hden_pos : 0 < (j - 1).factorial * (m - j - 1).factorial *
      (B - j).factorial * (A - B - (m - j)).factorial *
      (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hden_pos
  have hf_m : m * (m - 1) * (m - 2).factorial = m.factorial := by
    have h1 : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
      have := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0); simpa [show m - 1 - 1 = m - 2 by omega] using this
    rw [mul_assoc, h1]
    exact Nat.mul_factorial_pred (by omega : m ≠ 0)
  have hf_A : A * (A - 1).factorial = A.factorial := Nat.mul_factorial_pred (by omega)
  have hf_AB : (A - B) * (A - B - 1).factorial = (A - B).factorial := Nat.mul_factorial_pred (by omega)
  have h1 : (m - 2).choose (j - 1) * (j - 1).factorial * (m - j - 1).factorial = (m - 2).factorial := by
    rw [← hsub1]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : A.choose m * m.factorial * (A - m).factorial = A.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmA
  have h3 : (A - m).choose (B - j) * (B - j).factorial * (A - B - (m - j)).factorial = (A - m).factorial := by
    rw [← hsub2]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : (A - 1).choose (B - 1) * (B - 1).factorial * (A - B).factorial = (A - 1).factorial := by
    rw [← hsub3]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h5 : (B - 1).choose (j - 1) * (j - 1).factorial * (B - j).factorial = (B - 1).factorial := by
    rw [← hsub4]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h6 : (A - B - 1).choose (m - j - 1) * (m - j - 1).factorial * (A - B - (m - j)).factorial = (A - B - 1).factorial := by
    rw [← hsub5]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  calc m * (m - 1) * (m - 2).choose (j - 1) * (A.choose m * (A - m).choose (B - j)) *
        ((j - 1).factorial * (m - j - 1).factorial * (B - j).factorial * (A - B - (m - j)).factorial *
          (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial)
      = ((m - 2).choose (j - 1) * (j - 1).factorial * (m - j - 1).factorial) *
        (m * (m - 1) * (m - 2).factorial) *
        (A.choose m * ((A - m).choose (B - j) * (B - j).factorial * (A - B - (m - j)).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = (m - 2).factorial * (m.factorial * (A.choose m * (A - m).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [h1, hf_m, h3]; ring
    _ = (m - 2).factorial * (A.choose m * m.factorial * (A - m).factorial) *
        ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = (m - 2).factorial * A.factorial * ((B - 1).factorial * (A - B - 1).factorial) := by rw [h2]
    _ = (m - 2).factorial * (A * (A - 1).factorial) * ((B - 1).factorial * (A - B - 1).factorial) := by rw [hf_A]
    _ = (m - 2).factorial * A * ((A - 1).choose (B - 1) * (B - 1).factorial * (A - B).factorial) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [h4]; ring
    _ = (m - 2).factorial * A * ((A - 1).choose (B - 1) * (B - 1).factorial * ((A - B) * (A - B - 1).factorial)) *
        ((B - 1).factorial * (A - B - 1).factorial) := by rw [hf_AB]
    _ = A * (A - B) * (A - 1).choose (B - 1) * (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial *
        ((B - 1).factorial * (A - B - 1).factorial) := by ring
    _ = A * (A - B) * (A - 1).choose (B - 1) * (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial *
        (((B - 1).choose (j - 1) * (j - 1).factorial * (B - j).factorial) *
         ((A - B - 1).choose (m - j - 1) * (m - j - 1).factorial * (A - B - (m - j)).factorial)) := by rw [h5, h6]
    _ = A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) * (A - B - 1).choose (m - j - 1) *
        ((j - 1).factorial * (m - j - 1).factorial * (B - j).factorial * (A - B - (m - j)).factorial *
          (m - 2).factorial * (B - 1).factorial * (A - B - 1).factorial) := by ring

private lemma coeff_pow_eq_zero_of_out {p : ℕ} {F : ℕ[X]}
    (hF : ∀ d : ℕ, F.coeff d ≠ 0 → 1 ≤ d ∧ d ≤ p - 1) :
    ∀ m d : ℕ, (F ^ m).coeff d ≠ 0 → m ≤ d ∧ d ≤ m * (p - 1)
  | 0, d, hd => by
    simp only [pow_zero, coeff_one] at hd
    split_ifs at hd with h
    · subst h; simp
    · exact absurd rfl hd
  | m + 1, d, hd => by
    rw [pow_succ, coeff_mul] at hd
    obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hsum : u + v = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have hu : (F ^ m).coeff u ≠ 0 := left_ne_zero_of_mul hne
    have hv : F.coeff v ≠ 0 := right_ne_zero_of_mul hne
    have ⟨h1, h2⟩ := coeff_pow_eq_zero_of_out hF m u hu
    have ⟨h3, h4⟩ := hF v hv
    constructor
    · omega
    · rw [Nat.add_one_mul]; omega

/-- Coefficient of `(1 + X^p)^n` at any index `k`. -/
private lemma coeff_one_add_X_pow (p n k : ℕ) (hp : 0 < p) :
    ((1 + X ^ p : ℕ[X]) ^ n).coeff k = if p ∣ k then n.choose (k / p) else 0 := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((X ^ p) ^ i * 1 ^ (n - i) * (n.choose i : ℕ[X])).coeff k =
      if i * p = k then n.choose i else 0 := by
    intro i _
    rw [one_pow, mul_one, ← pow_mul, mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow]
    simp [mul_comm, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdvd : p ∣ k
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hp]
    by_cases hq : q ≤ n
    · rw [Finset.sum_eq_single q]
      · simp [mul_comm]
      · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Nat.eq_of_mul_eq_mul_right hp (by linarith)
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg]; intro h
      have : i = q := Nat.eq_of_mul_eq_mul_right hp (by linarith)
      have := Finset.mem_range.mp hi; omega
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro h; exact hdvd ⟨i, by linarith⟩

/-- Jacobsthal's binomial congruence for odd primes `p >= 3`. -/
private lemma jacobsthal_choose {p A B a c : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hB1 : 1 ≤ B) (hBA : B < A)
    (ha : p ^ a ∣ A) (hc : p ^ c ∣ A - B) :
    A.choose B ≤ (A * p).choose (B * p) ∧
      p ^ (2 + a + c) ∣ (A * p).choose (B * p) - A.choose B := by
  have : Fact p.Prime := ⟨hp⟩
  let F : ℕ[X] := ∑ j ∈ Finset.Ico 1 p, C (p.choose j / p) * X ^ j
  have hF_supp : ∀ d : ℕ, F.coeff d ≠ 0 → 1 ≤ d ∧ d ≤ p - 1 := by
    intro d hd
    rw [finsetSum_coeff] at hd
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [coeff_C_mul_X_pow] at hne
    split_ifs at hne with h
    · subst h; simp only [Finset.mem_Ico] at hj; omega
    · exact absurd rfl hne
  have hbin : ((1 + X : ℕ[X]) ^ p) = (1 + X ^ p) + C p * F := by
    rw [add_comm (1 : ℕ[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    have hrw : (1 : ℕ[X]) + (X ^ p + ∑ x ∈ Finset.Ico 1 p, X ^ x * (p.choose x : ℕ[X])) =
        (1 + X ^ p) + ∑ x ∈ Finset.Ico 1 p, X ^ x * (p.choose x : ℕ[X]) := by ring
    rw [hrw]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    rw [← mul_assoc, ← map_mul,
        Nat.mul_div_cancel' (hp.dvd_choose_self (by omega : j ≠ 0) hj.2), ← C_eq_natCast, mul_comm]
    rfl
  have hpow_eq : ((1 + X : ℕ[X]) ^ (A * p)) =
      ∑ m ∈ Finset.range (A + 1), C (A.choose m) * (C p * F) ^ m * (1 + X ^ p) ^ (A - m) := by
    rw [mul_comm A p, pow_mul, hbin, add_comm (1 + X ^ p) (C p * F), add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (↑(A.choose m) : ℕ[X]) = C (A.choose m) from (C_eq_natCast _).symm]; ring
  have hcoeff := congrArg (fun q : ℕ[X] => q.coeff (B * p)) hpow_eq
  have hlhs : ((1 + X : ℕ[X]) ^ (A * p)).coeff (B * p) = (A * p).choose (B * p) := by
    rw [add_comm, add_pow, finsetSum_coeff]
    rw [Finset.sum_eq_single (B * p)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by nlinarith [hp.pos])) h
  rw [hlhs, finsetSum_coeff] at hcoeff
  have hm0 : (C (A.choose 0) * (C p * F) ^ 0 * (1 + X ^ p) ^ (A - 0)).coeff (B * p) = A.choose B := by
    simp [coeff_one_add_X_pow p A (B * p) hp.pos, Nat.mul_div_cancel _ hp.pos]
  have hm1 : (C (A.choose 1) * (C p * F) ^ 1 * (1 + X ^ p) ^ (A - 1)).coeff (B * p) = 0 := by
    simp only [pow_one, Nat.choose_one_right, mul_assoc, coeff_C_mul]
    rw [coeff_mul]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uv huv => ?_))
    have hsum : uv.1 + uv.2 = B * p := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    by_cases h1 : F.coeff uv.1 = 0
    · simp [h1]
    · have ⟨hlo, hhi⟩ := hF_supp uv.1 h1
      rw [coeff_one_add_X_pow p (A - 1) uv.2 hp.pos, if_neg]
      simp only [mul_zero]
      rintro ⟨q, hq⟩
      have : p ∣ uv.1 := ⟨B - q, by
        have hqle : q ≤ B := by
          by_contra hgt; push Not at hgt
          have : (B + 1) * p ≤ q * p := Nat.mul_le_mul_right p hgt
          nlinarith
        rw [Nat.mul_sub_left_distrib, ← hq, mul_comm p B]; omega⟩
      have := Nat.le_of_dvd (by omega) this; omega
  have hsplitA : Finset.range (A + 1) = insert 0 (insert 1 (Finset.Icc 2 A)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplitA, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hm0, hm1, zero_add] at hcoeff
  refine ⟨by omega, ?_⟩
  rw [hcoeff, Nat.add_sub_cancel_left]
  refine Finset.dvd_sum fun m hm => ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmA : m ≤ A := (Finset.mem_Icc.mp hm).2
  rw [mul_pow, show C (A.choose m) * (C p ^ m * F ^ m) * (1 + X ^ p) ^ (A - m) =
      C (A.choose m * p ^ m) * (F ^ m * (1 + X ^ p) ^ (A - m)) by rw [map_mul, map_pow]; ring,
      coeff_C_mul, coeff_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun uv huv => ?_
  have hsum : uv.1 + uv.2 = B * p := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  by_cases h1 : (F ^ m).coeff uv.1 = 0
  · simp [h1]
  · rw [coeff_one_add_X_pow p (A - m) uv.2 hp.pos]
    by_cases hd2 : p ∣ uv.2
    · rw [if_pos hd2]
      obtain ⟨i, hi⟩ := hd2
      have hile : i ≤ B := by
        by_contra hgt; push Not at hgt
        have : (B + 1) * p ≤ i * p := Nat.mul_le_mul_right p hgt
        nlinarith
      let j : ℕ := B - i
      have hdu : uv.1 = j * p := by
        have := Nat.mul_sub_right_distrib B i p
        dsimp [j]; rw [Nat.mul_sub_right_distrib]; rw [mul_comm p i] at hi; omega
      have hi_eq : i = B - j := by omega
      rw [show uv.2 / p = i by rw [hi, Nat.mul_div_cancel_left i hp.pos], hi_eq]
      have ⟨hlo, hhi⟩ := coeff_pow_eq_zero_of_out hF_supp m uv.1 h1
      rw [hdu] at hlo hhi
      have hj1 : 1 ≤ j := by
        by_contra hj0; push Not at hj0; simp [show j = 0 by omega] at hlo; omega
      have hjm : j < m := by
        by_contra hge; push Not at hge
        have h1 : m * p ≤ j * p := Nat.mul_le_mul_right p hge
        have h2 : m * (p - 1) < m * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      by_cases hjB : j ≤ B
      · by_cases hmB : m - j ≤ A - B
        · -- Core divisibility via `jacobsthal_id`!
          let D : ℕ := m * (m - 1) * (m - 2).choose (j - 1)
          have hid := jacobsthal_id (A := A) (B := B) (m := m) (j := j) hm2 hj1 hjm hjB hmB
          have hD_pos : 0 < D := by
            dsimp [D]
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
          have hD_dvd_fac : D ∣ m.factorial := by
            dsimp [D]
            have h1 : (m - 2).choose (j - 1) ∣ (m - 2).factorial := by
              exact ⟨(j - 1).factorial * (m - 2 - (j - 1)).factorial,
                by rw [← Nat.choose_mul_factorial_mul_factorial (by omega : j - 1 ≤ m - 2)]; ring⟩
            have h2 : m * (m - 1) * (m - 2).factorial = m.factorial := by
              have h' : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
                have := Nat.mul_factorial_pred (by omega : m - 1 ≠ 0)
                simpa [show m - 1 - 1 = m - 2 by omega] using this
              rw [mul_assoc, h']; exact Nat.mul_factorial_pred (by omega)
            rw [← h2]; exact Nat.mul_dvd_mul_left _ h1
          let v : ℕ := padicValNat p D
          have hv_le : v ≤ m - 2 := by
            have hfac_le : (p - 1) * padicValNat p m.factorial ≤ m - 1 :=
              padicValNat_factorial_bound hp hp3 m (by omega)
            have hv_fac : v ≤ padicValNat p m.factorial :=
              padicValNat_dvd_iff_le (Nat.factorial_ne_zero m) |>.mp (dvd_trans pow_padicValNat_dvd hD_dvd_fac)
            have h2v : 2 * padicValNat p m.factorial ≤ m - 1 :=
              le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1)) hfac_le
            omega
          let D' : ℕ := D / p ^ v
          have hD_eq : D = p ^ v * D' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
          have hD'_ndvd : ¬ p ∣ D' := by
            intro hd
            have : p ^ (v + 1) ∣ D := by
              rw [pow_succ, hD_eq]; exact Nat.mul_dvd_mul_left _ hd
            have := (padicValNat_dvd_iff_le hD_pos.ne').mp this
            omega
          have hcop : Nat.Coprime (p ^ (2 + a + c)) D' :=
            (hp.coprime_iff_not_dvd.mpr hD'_ndvd).pow_left _
          let Q : ℕ := A.choose m * p ^ m * ((F ^ m).coeff uv.1 * (A - m).choose (B - j))
          have hDQ_dvd : p ^ (v + (2 + a + c)) ∣ D * Q := by
            have hDQ_eq : D * Q =
                p ^ m * (A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
                  (A - B - 1).choose (m - j - 1)) * (F ^ m).coeff uv.1 := by
              dsimp [D, Q]
              calc m * (m - 1) * (m - 2).choose (j - 1) *
                    (A.choose m * p ^ m * ((F ^ m).coeff uv.1 * (A - m).choose (B - j)))
                  = p ^ m * (m * (m - 1) * (m - 2).choose (j - 1) * (A.choose m * (A - m).choose (B - j))) *
                    (F ^ m).coeff uv.1 := by ring
                _ = _ := by rw [hid]
            rw [hDQ_eq]
            have hpow_dvd : p ^ (v + (2 + a + c)) ∣ p ^ m * (A * (A - B)) := by
              calc p ^ (v + (2 + a + c))
                  ∣ p ^ (m + a + c) := Nat.pow_dvd_pow p (by omega)
                _ = p ^ m * (p ^ a * p ^ c) := by rw [pow_add, pow_add, mul_assoc]
                _ ∣ p ^ m * (A * (A - B)) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul ha hc)
            calc p ^ (v + (2 + a + c))
                ∣ p ^ m * (A * (A - B)) := hpow_dvd
              _ ∣ p ^ m * (A * (A - B) * (A - 1).choose (B - 1) * (B - 1).choose (j - 1) *
                    (A - B - 1).choose (m - j - 1)) * (F ^ m).coeff uv.1 := by
                    refine dvd_mul_of_dvd_left ?_ _
                    refine Nat.mul_dvd_mul_left _ ?_
                    exact ⟨(A - 1).choose (B - 1) * (B - 1).choose (j - 1) * (A - B - 1).choose (m - j - 1), by ring⟩
          have hcancel : p ^ (2 + a + c) ∣ D' * Q := by
            rw [hD_eq, mul_assoc, pow_add] at hDQ_dvd
            exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hDQ_dvd
          exact hcop.dvd_of_dvd_mul_left hcancel
        · have : (A - m).choose (B - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [this]
      · omega
    · simp [hd2]

private lemma add_mul_choose_eq_mul_choose (m k : ℕ) (hm : 1 ≤ m) :
    (m + k) * (m - 1 + k).choose k = m * (m + k).choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m - 1 + k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + k)
  have hpos : 0 < k.factorial * (m - 1).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
  have hf2 : (m + k) * (m - 1 + k).factorial = (m + k).factorial := by
    have := Nat.mul_factorial_pred (by omega : m + k ≠ 0)
    simpa [show m + k - 1 = m - 1 + k by omega] using this
  have hsub1 : m - 1 + k - k = m - 1 := by omega
  have hsub2 : m + k - k = m := by omega
  rw [hsub1] at h1; rw [hsub2] at h2
  calc (m + k) * (m - 1 + k).choose k * (k.factorial * (m - 1).factorial)
      = (m + k) * ((m - 1 + k).choose k * k.factorial * (m - 1).factorial) := by ring
    _ = (m + k) * (m - 1 + k).factorial := by rw [h1]
    _ = (m + k).factorial := hf2
    _ = (m + k).choose k * k.factorial * m.factorial := h2.symm
    _ = (m + k).choose k * k.factorial * (m * (m - 1).factorial) := by rw [hf1]
    _ = m * (m + k).choose k * (k.factorial * (m - 1).factorial) := by ring

private lemma mul_choose_eq_mul_choose_pred (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * (m - 1 + k).choose k = m * (m - 1 + k).choose (k - 1) := by
  have h := Nat.choose_succ_right_eq (m - 1 + k) (k - 1)
  have h1 : k - 1 + 1 = k := by omega
  have h2 : m - 1 + k - (k - 1) = m := by omega
  rw [h1, h2] at h
  linarith

private lemma term_nondiv_dvd {N r p j : ℕ}
    (hN1 : 1 ≤ N) (hp : p.Prime) (hp5 : p ≠ 5) (hpr : p ^ r ∣ N * p) (hnd : ¬ p ∣ j) :
    p ^ (2 * r) ∣ (N * p - 1 + j).choose j * (N * p).choose (5 * j) := by
  have hj_pos : 1 ≤ j := by
    by_contra h0; exact hnd (by simp [show j = 0 by omega])
  have hcop_j : Nat.Coprime (p ^ r) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left r
  have hcop_5 : Nat.Coprime (p ^ r) 5 := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left r
    intro hd
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hd)
  have hcop_5j : Nat.Coprime (p ^ r) (5 * j) := hcop_5.mul_right hcop_j
  have hN_pos : 1 ≤ N * p := Nat.mul_pos hN1 hp.pos
  have h1 : p ^ r ∣ (N * p - 1 + j).choose j := by
    have hd : p ^ r ∣ j * (N * p - 1 + j).choose j := by
      rw [mul_choose_eq_mul_choose_pred (N * p) j hN_pos hj_pos]
      exact dvd_mul_of_dvd_left hpr _
    exact hcop_j.dvd_of_dvd_mul_left hd
  have h2 : p ^ r ∣ (N * p).choose (5 * j) := by
    have hd : p ^ r ∣ (5 * j) * (N * p).choose (5 * j) := by
      rw [choose_eq_mul_pred hN_pos (by omega)]
      exact dvd_mul_of_dvd_left hpr _
    exact hcop_5j.dvd_of_dvd_mul_left hd
  rw [two_mul, pow_add]
  exact Nat.mul_dvd_mul h1 h2

end OMA.P_oeis_a350407_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a350407_c2.main := by
  intro n r p hn hr hp hp3 hp5
  open OMA.S_oeis_a350407_c2 OMA.P_oeis_a350407_c2 in
  have : Fact p.Prime := ⟨hp⟩
  let N : ℕ := n * p ^ (r - 1)
  have hNp : n * p ^ r = N * p := by
    dsimp [N]; rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
  have hN1 : 1 ≤ N := Nat.mul_pos hn (Nat.one_le_pow _ _ hp.pos)
  have hp_r1_N : p ^ (r - 1) ∣ N := dvd_mul_left _ n
  have hp_r_Np : p ^ r ∣ N * p := by rw [← hNp]; exact dvd_mul_left _ n
  rw [hNp]
  unfold a
  have hsplit : (Finset.range (N * p + 1)) =
      (Finset.range (N * p + 1)).filter (fun j => p ∣ j) ∪
      (Finset.range (N * p + 1)).filter (fun j => ¬ p ∣ j) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.range (N * p + 1)).filter (fun j => p ∣ j))
      ((Finset.range (N * p + 1)).filter (fun j => ¬ p ∣ j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hsplit, Finset.sum_union hdisj]
  have hrest_zero : ∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => ¬ p ∣ j),
      (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ) ≡
      0 [ZMOD (p : ℤ) ^ (2 * r)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj => ?_
    have hnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    exact_mod_cast term_nondiv_dvd hN1 hp hp5 hp_r_Np hnd
  have hdiv_eq : ∑ j ∈ (Finset.range (N * p + 1)).filter (fun j => p ∣ j),
      (-1 : ℤ) ^ (N * p - j) * ((N * p - 1 + j).choose j : ℤ) * ((N * p).choose (5 * j) : ℤ) =
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (N - k) * ((N * p - 1 + k * p).choose (k * p) : ℤ) * ((N * p).choose (5 * k * p) : ℤ) := by
    refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by
        have : j / p ≤ N := Nat.div_le_of_le_mul (by nlinarith)
        omega)
    · intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      refine ⟨k * p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith [hp.pos]), dvd_mul_left p k⟩,
        Nat.mul_div_cancel k hp.pos⟩
    · intro j hj
      have hjd := (Finset.mem_filter.mp hj).2
      have hjle : j ≤ N * p := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      set k := j / p
      have hj_eq : j = k * p := (Nat.div_mul_cancel hjd).symm
      have hk_le : k ≤ N := by nlinarith [hp.pos]
      have hsign : (-1 : ℤ) ^ (N * p - k * p) = (-1 : ℤ) ^ (N - k) := by
        rw [← Nat.sub_mul, mul_comm, pow_mul,
            show (-1 : ℤ) ^ p = -1 from Odd.neg_one_pow (hp.odd_of_ne_two (by omega))]
      rw [hj_eq, hsign, show 5 * (k * p) = 5 * k * p by ring]
  rw [hdiv_eq]
  have hmain : ∑ k ∈ Finset.range (N + 1),
      (-1 : ℤ) ^ (N - k) * ((N * p - 1 + k * p).choose (k * p) : ℤ) * ((N * p).choose (5 * k * p) : ℤ) ≡
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ (N - k) * ((N - 1 + k).choose k : ℤ) * (N.choose (5 * k) : ℤ)
      [ZMOD (p : ℤ) ^ (2 * r)] := by
    refine Int.ModEq.sum fun k _ => ?_
    rw [mul_assoc ((-1 : ℤ) ^ (N - k)), mul_assoc ((-1 : ℤ) ^ (N - k))]
    refine Int.ModEq.mul_left _ (Int.ModEq.symm ?_)
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      by_cases h5k : N < 5 * k
      · rw [Nat.choose_eq_zero_of_lt (by nlinarith [hp.pos] : N * p < 5 * k * p),
            Nat.choose_eq_zero_of_lt h5k]
        simp
      · push Not at h5k
        set X1 := (N * p).choose (5 * k * p)
        set Y1 := N.choose (5 * k)
        set X2 := (N * p - 1 + k * p).choose (k * p)
        set Y2 := (N - 1 + k).choose k
        rw [Int.modEq_iff_dvd]
        have hdiff : (X2 : ℤ) * (X1 : ℤ) - (Y2 : ℤ) * (Y1 : ℤ) =
            ((X2 : ℤ) - (Y2 : ℤ)) * (Y1 : ℤ) + (X2 : ℤ) * ((X1 : ℤ) - (Y1 : ℤ)) := by ring
        rw [hdiff]
        have hd2 : (p : ℤ) ^ (2 * r) ∣ (X2 : ℤ) - (Y2 : ℤ) := by
          have hjac := jacobsthal_choose hp hp3 hk1 (by omega : k < N + k)
            (a := padicValNat p (N + k)) (c := r - 1) pow_padicValNat_dvd
            (by simpa [Nat.add_sub_cancel] using hp_r1_N)
          set s := padicValNat p (N + k)
          let u := (N + k) / p ^ s
          have hNk_eq : N + k = p ^ s * u := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
          have hu_nd : ¬ p ∣ u := by
            intro hd
            have : p ^ (s + 1) ∣ N + k := by
              rw [pow_succ, hNk_eq]; exact Nat.mul_dvd_mul_left _ hd
            have := (padicValNat_dvd_iff_le (by omega : N + k ≠ 0)).mp this
            omega
          have hX2_rel : (N + k) * X2 = N * ((N + k) * p).choose (k * p) := by
            have := add_mul_choose_eq_mul_choose (N * p) (k * p) (by nlinarith [hp.pos])
            have heq_add : N * p + k * p = (N + k) * p := (Nat.add_mul N k p).symm
            rw [heq_add] at this
            have hmul := Nat.eq_of_mul_eq_mul_right hp.pos
              (show (N + k) * X2 * p = N * ((N + k) * p).choose (k * p) * p by
                calc (N + k) * X2 * p = (N + k) * p * X2 := by ring
                  _ = N * p * ((N + k) * p).choose (k * p) := this
                  _ = N * ((N + k) * p).choose (k * p) * p := by ring)
            exact hmul
          have hY2_rel : (N + k) * Y2 = N * (N + k).choose k :=
            add_mul_choose_eq_mul_choose N k hN1
          have hle : Y2 ≤ X2 := by
            have : (N + k) * Y2 ≤ (N + k) * X2 := by
              rw [hY2_rel, hX2_rel]; exact Nat.mul_le_mul_left N hjac.1
            exact Nat.le_of_mul_le_mul_left this (by omega)
          have hnat : p ^ (2 * r) ∣ X2 - Y2 := by
            have hmul : p ^ (s + 2 * r) ∣ (N + k) * (X2 - Y2) := by
              rw [Nat.mul_sub_left_distrib, hX2_rel, hY2_rel, ← Nat.mul_sub_left_distrib]
              calc p ^ (s + 2 * r)
                  = p ^ (r - 1) * p ^ (2 + s + (r - 1)) := by rw [← pow_add]; congr 1; omega
                _ ∣ N * (((N + k) * p).choose (k * p) - (N + k).choose k) :=
                  Nat.mul_dvd_mul hp_r1_N hjac.2
            rw [hNk_eq, mul_assoc, pow_add] at hmul
            have hcancel : p ^ (2 * r) ∣ u * (X2 - Y2) :=
              (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos s)).mp hmul
            exact ((hp.coprime_iff_not_dvd.mpr hu_nd).pow_left _).dvd_of_dvd_mul_left hcancel
          have : (X2 : ℤ) - (Y2 : ℤ) = ((X2 - Y2 : ℕ) : ℤ) := by omega
          rw [this]; exact_mod_cast hnat
        have hd1 : (p : ℤ) ^ (2 * r) ∣ (X2 : ℤ) * ((X1 : ℤ) - (Y1 : ℤ)) := by
          by_cases heq5 : 5 * k = N
          · have h1 : X1 = 1 := by simp [X1, heq5, Nat.choose_self]
            have h2 : Y1 = 1 := by simp [Y1, heq5, Nat.choose_self]
            simp [h1, h2]
          · have h5lt : 5 * k < N := by omega
            set e := padicValNat p k
            by_cases hre : r - 1 ≤ e
            · have hc : p ^ (r - 1) ∣ N - 5 * k := by
                have hk_d : p ^ (r - 1) ∣ k := dvd_trans (Nat.pow_dvd_pow p hre) pow_padicValNat_dvd
                exact Nat.dvd_sub hp_r1_N (dvd_mul_of_dvd_right hk_d 5)
              have hjac := jacobsthal_choose hp hp3 (by omega : 1 ≤ 5 * k) h5lt hp_r1_N hc
              have hnat : p ^ (2 * r) ∣ X1 - Y1 := by
                rw [show 2 * r = 2 + (r - 1) + (r - 1) by omega]; exact hjac.2
              refine dvd_mul_of_dvd_right ?_ _
              have : (X1 : ℤ) - (Y1 : ℤ) = ((X1 - Y1 : ℕ) : ℤ) := by have := hjac.1; omega
              rw [this]; exact_mod_cast hnat
            · have hc : p ^ e ∣ N - 5 * k := by
                have hN_d : p ^ e ∣ N := dvd_trans (Nat.pow_dvd_pow p (by omega)) hp_r1_N
                exact Nat.dvd_sub hN_d (dvd_mul_of_dvd_right pow_padicValNat_dvd 5)
              have hjac := jacobsthal_choose hp hp3 (by omega : 1 ≤ 5 * k) h5lt hp_r1_N hc
              have hX2_d : p ^ (r - 1 - e) ∣ X2 := by
                let k' := k / p ^ e
                have hk_eq : k = p ^ e * k' := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
                have hk'_nd : ¬ p ∣ k' := by
                  intro hd
                  have : p ^ (e + 1) ∣ k := by
                    rw [pow_succ, hk_eq]; exact Nat.mul_dvd_mul_left _ hd
                  have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp this
                  omega
                have hrel : k * X2 = N * (N * p - 1 + k * p).choose (k * p - 1) := by
                  have h' := mul_choose_eq_mul_choose_pred (N * p) (k * p) (by nlinarith [hp.pos]) (by nlinarith [hp.pos])
                  exact Nat.eq_of_mul_eq_mul_right hp.pos (by
                    calc k * X2 * p = (k * p) * X2 := by ring
                      _ = (N * p) * (N * p - 1 + k * p).choose (k * p - 1) := h'
                      _ = N * (N * p - 1 + k * p).choose (k * p - 1) * p := by ring)
                have hmul : p ^ (r - 1) ∣ k * X2 := by
                  rw [hrel]; exact dvd_mul_of_dvd_left hp_r1_N _
                rw [hk_eq, mul_assoc, show r - 1 = e + (r - 1 - e) by omega, pow_add] at hmul
                have hcancel := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp hmul
                exact ((hp.coprime_iff_not_dvd.mpr hk'_nd).pow_left _).dvd_of_dvd_mul_left hcancel
              have hnat : p ^ (2 * r) ∣ X2 * (X1 - Y1) := by
                rw [show 2 * r = (r - 1 - e) + (2 + (r - 1) + e) by omega, pow_add]
                exact Nat.mul_dvd_mul hX2_d hjac.2
              have : (X1 : ℤ) - (Y1 : ℤ) = ((X1 - Y1 : ℕ) : ℤ) := by have := hjac.1; omega
              rw [this]; exact_mod_cast hnat
        exact dvd_add (dvd_mul_of_dvd_left hd2 _) hd1
  simpa [add_zero] using hmain.add hrest_zero
