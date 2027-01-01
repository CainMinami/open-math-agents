import OMAStatements.S_oeis_a185943_c2

open PowerSeries OMA.S_oeis_a185943_c2

private lemma stepB (n k : ℕ) :
    ballot (k+1) (n+1) = ballot k (n+1) + ballot (k+2) n := by
  cases n with
  | zero =>
    simp [ballot]
  | succ n =>
    let a := 2*(n+1)+k+1
    simp only [ballot]
    rw [show 2*(n+1)+(k+1)+1 = a+1 by unfold a; omega,
        show 2*n+(k+2)+1 = a by unfold a; omega,
        Nat.choose_succ_succ a (n+1), Nat.choose_succ_succ a n]
    change ((_ : ℕ) : ℚ) - _ = (Nat.choose a (n+2) : ℚ) - Nat.choose a (n+1) + _
    push_cast
    ring

private lemma cat2 (n : ℕ) : coeff n (catGF ^ 2) = (catalan (n+1) : ℚ) := by
  simp [pow_two, coeff_mul, catGF, catalan_succ']

private lemma eqC : catGF = 1 + catGF ^ 2 * X := by
  ext n
  cases n with
  | zero => simp [catGF, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_add, ← pow_one (X : PowerSeries ℚ), coeff_mul_X_pow, cat2]
    simp [catGF]

private lemma powers (n k : ℕ) : coeff n (catGF ^ k) = ballot k n := by
  induction n generalizing k with
  | zero => simp [ballot, coeff_zero_eq_constantCoeff, catGF]
  | succ n ih =>
    induction k with
    | zero =>
      have h := Nat.choose_symm (show n ≤ 2*n+0+1 by omega)
      rw [show 2*n+0+1-n = n+1 by omega] at h
      rw [pow_zero, ballot, h, sub_self]
      simp
    | succ k hk =>
      have e : catGF ^ (k+1) = catGF ^ k + catGF ^ (k+2) * X := by
        calc
          _ = catGF ^ k * (1 + catGF ^ 2 * X) := by rw [← eqC, pow_succ]
          _ = _ := by ring
      rw [e, map_add, ← pow_one (X : PowerSeries ℚ), coeff_mul_X_pow, hk, ih, stepB]

private noncomputable def G : PowerSeries ℚ := (1-X)⁻¹

private lemma geo (n : ℕ) : coeff n G = 1 := by
  have e : (1-X) * G = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  rw [sub_mul, one_mul, mul_comm X G, ← pow_one (X : PowerSeries ℚ)] at e
  induction n with
  | zero => simp [G, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    have h := congrArg (coeff (R := ℚ) (n+1)) e
    rw [map_sub, coeff_mul_X_pow, ih] at h
    simpa [sub_eq_zero] using h

private lemma conv (p q : PowerSeries ℚ) (n : ℕ) :
    coeff n (p*q) = ∑ t ∈ Finset.range (n+1), coeff t p * coeff (n-t) q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i p * coeff j q)]

private lemma partialSumGF (p : PowerSeries ℚ) (n : ℕ) :
    coeff n (p*G) = ∑ t ∈ Finset.range (n+1), coeff t p := by
  simp [conv, geo]

private lemma shiftR (n k : ℕ) : R (n+k) k = coeff n (catGF ^ k * G ^ 2) := by
  unfold R
  change coeff (n+k) (G ^ 2 * (X * catGF) ^ k) = _
  rw [show G ^ 2 * (X * catGF) ^ k = catGF ^ k * G ^ 2 * X ^ k by ring,
      coeff_mul_X_pow]

theorem OMA.solution : type_of% @OMA.S_oeis_a185943_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k
    have gg (m : ℕ) : coeff m (G ^ 2) = ((m+1 : ℕ) : ℚ) := by
      simp [pow_two, partialSumGF, geo]
    rw [shiftR, conv]
    simp only [powers, gg, mul_comm]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [shiftR, pow_one, pow_two, ← mul_assoc, partialSumGF]
    simp [partialSumGF, catGF, A014140]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [shiftR, pow_two G, ← mul_assoc, partialSumGF]
    simp [partialSumGF, cat2, A014143, A014138]
