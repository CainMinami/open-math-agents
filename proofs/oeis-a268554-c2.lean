import OMAStatements.S_oeis_a268554_c2

namespace OMA.P_oeis_a268554_c2

open OMA.S_oeis_a268554_c2 MvPolynomial

private lemma coeff_P1_pow (n k : ℕ) :
    coeff (diagIdx n) (P1 ^ k) = if k = 4 * n then ((4 * n).choose (2 * n) : ℚ) else 0 := by
  unfold P1
  rw [add_pow, coeff_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      coeff (diagIdx n) ((X (R := ℚ) (0 : Fin 3)) ^ i * (X 1 * X 2) ^ (k - i) *
        ((k.choose i : ℕ) : MvPolynomial (Fin 3) ℚ)) =
      if i = 2 * n ∧ k - i = 2 * n then (k.choose i : ℚ) else 0 := by
    intro i _
    have hmon : (X (R := ℚ) (0 : Fin 3)) ^ i * (X 1 * X 2) ^ (k - i) *
        ((k.choose i : ℕ) : MvPolynomial (Fin 3) ℚ) =
        monomial (Finsupp.equivFunOnFinite.symm ![i, k - i, k - i]) (k.choose i : ℚ) := by
      have hc : ((k.choose i : ℕ) : MvPolynomial (Fin 3) ℚ) = monomial 0 (k.choose i : ℚ) := by
        rw [← C_apply, map_natCast]
      rw [hc, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul, monomial_mul, monomial_mul]
      apply congrArg₂ (fun s r => monomial s r)
      · refine Finsupp.ext fun j => ?_; fin_cases j <;> simp
      · ring
    rw [hmon, coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm ![i, k - i, k - i] = diagIdx n ↔
        i = 2 * n ∧ k - i = 2 * n := by
      unfold diagIdx
      rw [Equiv.apply_eq_iff_eq]
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h1, h2⟩
        ext j; fin_cases j <;> simp [← h1, h2]
    simp [hiff]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single (2 * n)]
    · simp [show 4 * n - 2 * n = 2 * n by omega]
    · intro i _ hne; simp [hne]
    · intro hmem; simp at hmem; omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [if_neg]
    rintro ⟨h1, h2⟩
    omega

private lemma coeff_P2_pow (n m : ℕ) :
    coeff (diagIdx n) (P2 ^ m) =
      if m = 3 * n then ((3 * n).choose n * (2 * n).choose n : ℚ) else 0 := by
  unfold P2
  rw [add_assoc, add_pow, coeff_sum]
  have houter : ∀ a ∈ Finset.range (m + 1),
      coeff (diagIdx n) (((X (R := ℚ) (0 : Fin 3)) * X 1) ^ a * (X 0 * X 2 + X 1 * X 2) ^ (m - a) *
        ((m.choose a : ℕ) : MvPolynomial (Fin 3) ℚ)) =
      if a = n ∧ m - a = 2 * n then (m.choose a * (2 * n).choose n : ℚ) else 0 := by
    intro a ha
    simp only [Finset.mem_range] at ha
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    have hinner : ∀ b ∈ Finset.range (m - a + 1),
        coeff (diagIdx n) (((X (R := ℚ) (0 : Fin 3)) * X 1) ^ a *
          ((X 0 * X 2) ^ b * (X 1 * X 2) ^ (m - a - b) *
            (((m - a).choose b : ℕ) : MvPolynomial (Fin 3) ℚ)) *
          ((m.choose a : ℕ) : MvPolynomial (Fin 3) ℚ)) =
        if a + b = 2 * n ∧ a + (m - a - b) = 2 * n ∧ b + (m - a - b) = 2 * n then
          ((m.choose a : ℚ) * ((m - a).choose b : ℚ)) else 0 := by
      intro b _
      have hmon : ((X (R := ℚ) (0 : Fin 3)) * X 1) ^ a *
          ((X 0 * X 2) ^ b * (X 1 * X 2) ^ (m - a - b) *
            (((m - a).choose b : ℕ) : MvPolynomial (Fin 3) ℚ)) *
          ((m.choose a : ℕ) : MvPolynomial (Fin 3) ℚ) =
          monomial (Finsupp.equivFunOnFinite.symm ![a + b, a + (m - a - b), b + (m - a - b)])
            ((m.choose a : ℚ) * ((m - a).choose b : ℚ)) := by
        have hc1 : (((m - a).choose b : ℕ) : MvPolynomial (Fin 3) ℚ) =
            monomial 0 ((m - a).choose b : ℚ) := by rw [← C_apply, map_natCast]
        have hc2 : ((m.choose a : ℕ) : MvPolynomial (Fin 3) ℚ) =
            monomial 0 (m.choose a : ℚ) := by rw [← C_apply, map_natCast]
        rw [hc1, hc2]
        simp only [mul_pow, X_pow_eq_monomial, monomial_mul]
        apply congrArg₂ (fun s r => monomial s r)
        · refine Finsupp.ext fun j => ?_
          rw [show (Finsupp.equivFunOnFinite.symm ![a + b, a + (m - a - b), b + (m - a - b)]) j =
            (![a + b, a + (m - a - b), b + (m - a - b)]) j from rfl]
          fin_cases j <;> simp <;> omega
        · ring
      rw [hmon, coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm ![a + b, a + (m - a - b), b + (m - a - b)] = diagIdx n ↔
          a + b = 2 * n ∧ a + (m - a - b) = 2 * n ∧ b + (m - a - b) = 2 * n := by
        unfold diagIdx
        rw [Equiv.apply_eq_iff_eq]
        constructor
        · intro h
          exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
        · rintro ⟨h1, h2, h3⟩
          ext j; fin_cases j <;> simp [h1, h2, h3]
      simp [hiff]
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hma
    · rcases hma with ⟨ha_eq, hma2⟩
      rw [Finset.sum_eq_single n]
      · rw [hma2, ha_eq]
        simp [show n + n = 2 * n by omega, show 2 * n - n = n by omega]
      · intro b _ hne
        rw [if_neg]; rintro ⟨h1, _, _⟩; omega
      · intro hmem; simp at hmem; omega
    · refine Finset.sum_eq_zero fun b hb => ?_
      simp only [Finset.mem_range] at hb
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      apply hma
      omega
  rw [Finset.sum_congr rfl houter]
  split_ifs with hm
  · subst hm
    rw [Finset.sum_eq_single n]
    · simp [show 3 * n - n = 2 * n by omega]
    · intro a _ hne; simp [hne]
    · intro hmem; simp at hmem; omega
  · refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_range] at ha
    rw [if_neg]
    rintro ⟨h1, h2⟩
    omega

private lemma diagA_closed (n : ℕ) :
    diagA n = ((4 * n).factorial : ℚ) * ((3 * n).factorial : ℚ) /
      ((n.factorial : ℚ) ^ 3 * ((2 * n).factorial : ℚ) ^ 2) := by
  unfold diagA
  have hs1 : ∑ k ∈ Finset.range (4 * n + 1), coeff (diagIdx n) (P1 ^ k) =
      ((4 * n).choose (2 * n) : ℚ) := by
    simp_rw [coeff_P1_pow]
    rw [Finset.sum_ite_eq']
    simp
  have hs2 : ∑ m ∈ Finset.range (3 * n + 1), coeff (diagIdx n) (P2 ^ m) =
      ((3 * n).choose n * (2 * n).choose n : ℚ) := by
    simp_rw [coeff_P2_pow]
    rw [Finset.sum_ite_eq']
    simp
  rw [hs1, hs2, Nat.cast_choose ℚ (by omega : 2 * n ≤ 4 * n),
    Nat.cast_choose ℚ (by omega : n ≤ 3 * n), Nat.cast_choose ℚ (by omega : n ≤ 2 * n)]
  have h1 : 4 * n - 2 * n = 2 * n := by omega
  have h2 : 3 * n - n = 2 * n := by omega
  have h3 : 2 * n - n = n := by omega
  rw [h1, h2, h3]
  field_simp

theorem main : type_of% @OMA.S_oeis_a268554_c2.main := by
  refine ⟨diagA_closed, fun n hn => ?_⟩
  rw [diagA_closed n, diagA_closed (n - 1)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, show 4 * (k + 1) = 4 * k + 4 by omega, show 3 * (k + 1) = 3 * k + 3 by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end OMA.P_oeis_a268554_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a268554_c2.main :=
  OMA.P_oeis_a268554_c2.main
