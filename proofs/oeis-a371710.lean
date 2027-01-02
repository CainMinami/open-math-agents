import OMAStatements.S_oeis_a371710

namespace OMA.P_oeis_a371710

open PowerSeries Finset

private def IsH (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n F = (z : ℚ) / (n.factorial : ℚ)

private lemma IsH.mul {F G : PowerSeries ℚ} (hF : IsH F) (hG : IsH G) : IsH (F * G) := fun n => by
  choose a ha using hF; choose b hb using hG
  refine ⟨∑ k ∈ range (n + 1), (n.choose k : ℤ) * a k * b (n - k), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j G),
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ha k, hb (n - k)]; push_cast; rw [Nat.cast_choose ℚ hkn]; field_simp

private lemma IsH.deriv {F : PowerSeries ℚ} (hF : IsH F) : IsH (derivative ℚ F) := fun n => by
  obtain ⟨a, ha⟩ := hF (n + 1)
  exact ⟨a, by rw [coeff_derivative, ha, Nat.factorial_succ]; push_cast; field_simp⟩

private lemma IsH.of_deriv {F : PowerSeries ℚ} (h0 : coeff 0 F = 0) (hd : IsH (derivative ℚ F)) :
    IsH F := fun n => by
  cases n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n =>
    obtain ⟨a, ha⟩ := hd n
    rw [coeff_derivative] at ha
    refine ⟨a, ?_⟩
    rw [Nat.factorial_succ]; push_cast
    apply mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0)
    rw [ha]; field_simp

private lemma IsH.div_pow {F : PowerSeries ℚ} (hF : IsH F) (h0 : coeff 0 F = 0) :
    ∀ m : ℕ, IsH ((1 / (m.factorial : ℚ)) • F ^ m)
  | 0 => fun n => ⟨if n = 0 then 1 else 0, by
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul, coeff_one]
      split_ifs with h <;> simp [h]⟩
  | m + 1 => by
    apply IsH.of_deriv
    · rw [coeff_smul, smul_eq_mul, coeff_zero_eq_constantCoeff, map_pow,
        ← coeff_zero_eq_constantCoeff, h0, zero_pow (Nat.succ_ne_zero m), mul_zero]
    · have hd : derivative ℚ ((1 / ((m + 1).factorial : ℚ)) • F ^ (m + 1)) =
          ((1 / (m.factorial : ℚ)) • F ^ m) * derivative ℚ F := by
        have hsm : derivative ℚ ((1 / ((m + 1).factorial : ℚ)) • F ^ (m + 1)) =
            (1 / ((m + 1).factorial : ℚ)) • derivative ℚ (F ^ (m + 1)) :=
          (derivative ℚ).toLinearMap.map_smul _ _
        rw [hsm, derivative_pow, Nat.add_sub_cancel, ← smul_mul_assoc]
        congr 1; ext k
        rw [coeff_smul, coeff_smul, ← nsmul_eq_mul, map_nsmul, smul_eq_mul, smul_eq_mul,
          nsmul_eq_mul, Nat.factorial_succ]
        push_cast; field_simp
      rw [hd]
      exact (hF.div_pow h0 m).mul hF.deriv


variable {F G : PowerSeries ℚ}

private lemma IsH.add (hf : IsH F) (hg : IsH G) : IsH (F + G) := fun n => by
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨b, hb⟩ := hg n
  exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add, add_div]⟩

private lemma IsH.neg (hf : IsH F) : IsH (-F) := fun n => by
  obtain ⟨a, ha⟩ := hf n
  exact ⟨-a, by simp [ha, neg_div]⟩

private lemma IsH.sub (hf : IsH F) (hg : IsH G) : IsH (F - G) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private lemma IsH.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, IsH (f i)) : IsH (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

-- Divisibility by three in the ring of integral exponential generating series.
private def D (F : PowerSeries ℚ) := IsH ((1 / 3 : ℚ) • F)

private lemma D.add (hf : D F) (hg : D G) : D (F + G) := by
  rw [D, smul_add]; exact IsH.add hf hg

private lemma D.mul (hf : D F) (hg : IsH G) : D (F * G) := by
  rw [D, ← smul_mul_assoc]; exact IsH.mul hf hg

private lemma D.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, D (f i)) : D (∑ i ∈ s, f i) := by
  rw [D, smul_sum]; exact IsH.sum _ _ h

private lemma triple (h : IsH F) {c : ℕ} (hc : 3 ∣ c) : D ((c : ℚ) • F) := fun n => by
  obtain ⟨q, rfl⟩ := hc
  obtain ⟨a, ha⟩ := h n
  exact ⟨q * a, by simp [ha]; ring⟩

set_option maxHeartbeats 600000 in
private theorem main_proved : type_of% @OMA.S_oeis_a371710.main := by
  intro a ha0 heq
  let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)
  have hA : IsH A := fun n => ⟨a n, by simp [A]⟩
  have hA0 : coeff 0 A = 0 := by simp [A, ha0]
  have hx : IsH (X : PowerSeries ℚ) := fun n => ⟨if n = 1 then 1 else 0, by
    rw [coeff_X]; split_ifs with h <;> simp [h]⟩
  have ho : IsH (1 : PowerSeries ℚ) := by simpa using hA.div_pow hA0 0
  let T (n : ℕ) := (1 / (n.factorial : ℚ)) • ((A ^ n - X) ^ n - (-X) ^ n)
  -- All terms from index three onwards vanish modulo three. In the binomial
  -- expansion the j-th divided power contributes the factor (nj)! / j!.
  have high (n : ℕ) (hn : 3 ≤ n) : D (T n) := by
    unfold T
    rw [sub_eq_add_neg (A ^ n), add_pow, sum_range_succ', Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero, add_sub_cancel_right, smul_sum]
    refine D.sum _ _ fun i hi => ?_
    let j := i + 1
    have hj : j ≤ n := mem_range.mp hi
    have hd : j.factorial ∣ (n * j).factorial :=
      Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : 3 ∣ (n * j).factorial / j.factorial := by
      apply (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos j)).mp
      rw [Nat.mul_div_cancel' hd]
      by_cases he : j = 1
      · simp [he, Nat.dvd_factorial (by decide : 0 < 3) hn]
      · exact dvd_trans (Nat.mul_dvd_mul_left j.factorial (by decide : 3 ∣ (3 : ℕ).factorial))
          ((Nat.factorial_mul_factorial_dvd_factorial_add j 3).trans
            (Nat.factorial_dvd_factorial (by have := Nat.mul_le_mul_right j hn; omega)))
    have h := triple ((hA.div_pow hA0 (n * j)).mul (hx.neg.div_pow (by simp) (n - j))) h3
    convert h using 1
    rw [← pow_mul, mul_comm _ ((n.choose (i + 1) : ℕ) : PowerSeries ℚ),
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul]
    congr 1
    change (1 / (n.factorial : ℚ)) * (n.choose j : ℚ) = _
    rw [Nat.cast_div hd (by positivity), Nat.cast_choose ℚ hj]
    field_simp
  have second : D (T 2 + X * A ^ 2) := by
    convert triple (hA.div_pow hA0 4) (by decide : 3 ∣ 12) using 1
    have hring : (A ^ 2 - X) ^ 2 = A ^ 4 - (2 : ℚ) • (X * A ^ 2) + X ^ 2 := by
      rw [Algebra.smul_def, map_ofNat]; ring
    ext r
    simp [T, hring, Nat.factorial]; ring
  let E := rescale (-1 : ℚ) (exp ℚ)
  let U := 1 - E
  have hu : IsH U := ho.sub fun n => ⟨(-1) ^ n, by simp [E, coeff_rescale, coeff_exp]; ring⟩
  have hres : D (A - X * A ^ 2 - U) := by
    intro k
    have hsum : coeff k (∑ n ∈ range (k + 1), T n) = coeff k U := by
      have hk := heq k
      dsimp only at hk
      simp only [T, map_sum, coeff_smul, smul_eq_mul, map_sub, mul_sub, sum_sub_distrib]
      rw [show ∑ n ∈ range (k + 1), (1 / (n.factorial : ℚ)) * coeff k ((A ^ n - X) ^ n) =
        if k = 0 then 1 else 0 from hk, sum_eq_single k]
      · rw [neg_pow, show (-1 : PowerSeries ℚ) ^ k = C ((-1 : ℚ) ^ k) by simp,
          coeff_C_mul, coeff_X_pow_self]
        simp [U, E, coeff_one, coeff_rescale, coeff_exp, mul_comm]
      · intro n _ hnk
        rw [neg_pow, show (-1 : PowerSeries ℚ) ^ n = C ((-1 : ℚ) ^ n) by simp,
          coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hnk), mul_zero, mul_zero]
      · simp
    have ht : D (∑ n ∈ range (k + 1),
        (T n - (if n = 1 then A else 0) + if n = 2 then X * A ^ 2 else 0)) := by
      refine D.sum _ _ fun n _ => ?_
      rcases n with _ | _ | _ | n
      · simp [T, D, IsH]; exact fun _ => ⟨0, by simp⟩
      · simp [T, D, IsH, sub_eq_add_neg, add_assoc]; exact fun _ => ⟨0, by simp⟩
      · simpa using second
      · simpa using high (n + 3) (by omega)
    obtain ⟨z, hz⟩ := ht k
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', coeff_smul,
      map_add, map_sub, hsum] at hz
    refine ⟨-z, ?_⟩
    rw [coeff_smul, map_sub, map_sub, Int.cast_neg, neg_div, ← hz]
    rcases k with _ | _ | k
    · simp [A, ha0]
    · simp [A, ha0]; ring
    · simp [mem_range]; ring
  -- Write B = A - X A². Then A² - B² = X A³ (2 - XA), and A³ is
  -- divisible by 3! by integrality of the divided powers. Thus A ≡ U + X U².
  have hc : D (A ^ 3) := by
    simpa [smul_smul, Nat.factorial] using triple (hA.div_pow hA0 3) (by decide : 3 ∣ 6)
  have hfinal : D (A - (U + X * U ^ 2)) := by
    rw [show A - (U + X * U ^ 2) =
      (A - X * A ^ 2 - U) * (1 + X * (A - X * A ^ 2 + U)) +
      A ^ 3 * (X ^ 2 * ((1 + 1) - X * A)) by ring]
    have hs (F : PowerSeries ℚ) (hf : IsH F) : IsH (F ^ 2) := by rw [sq]; exact hf.mul hf
    exact (hres.mul (ho.add (hx.mul ((hA.sub (hx.mul (hs A hA))).add hu)))).add
      (hc.mul ((hs X hx).mul ((ho.add ho).sub (hx.mul hA))))
  have formula (k : ℕ) (hk : 0 < k) :
      ∃ z : ℤ, a (k+1) = -(-1 : ℤ) ^ (k+1) + (k+1 : ℤ) * ((-2 : ℤ) ^ k - 2 * (-1 : ℤ) ^ k) +
        3 * z := by
    obtain ⟨z, hz⟩ := hfinal (k+1)
    refine ⟨z, ?_⟩
    rw [coeff_smul, map_sub, map_add, coeff_succ_X_mul, show U ^ 2 = 1 - (E + E) +
      rescale (-1 + -1 : ℚ) (exp ℚ) by
        rw [← exp_mul_exp_eq_exp_add]; unfold U E; ring] at hz
    simp [A, U, E, coeff_rescale, coeff_exp, coeff_one, hk.ne', Nat.factorial_succ] at hz
    apply Int.cast_injective (α := ℚ)
    push_cast
    field_simp at hz ⊢
    linear_combination hz
  intro n hn
  have res (r : ℕ) (hr : 2 ≤ 6*n+r) :
      (a (6*n+r) : ZMod 3) =
      -(-1 : ZMod 3) ^ r + r * (1 - 2 * (-1 : ZMod 3) ^ (r+1)) := by
    obtain ⟨z, hz⟩ := formula (6*n+r-1) (by omega)
    rw [show 6*n+r-1+1 = 6*n+r by omega, ← Nat.cast_succ,
      show (6*n+r-1).succ = 6*n+r by omega] at hz
    rw [hz]
    push_cast
    have he : (-1 : ZMod 3) ^ (6*n+r) = (-1 : ZMod 3) ^ r := by
      rw [pow_add, pow_mul]; norm_num
    have he' : (-1 : ZMod 3) ^ (6*n+r-1) = (-1 : ZMod 3) ^ (r+1) := by
      rw [show 6*n+r-1 = 2 * (3*n-1) + (r+1) by omega, pow_add, pow_mul]; norm_num
    rw [he, he', show (-2 : ZMod 3) = 1 by decide, one_pow,
      show (6 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide]
    ring
  have hmod3 (m r : ℕ) (hr : r < 3) (h : (a m : ZMod 3) = (r : ZMod 3)) : a m % 3 = (r : ℤ) := by
    have hd : (3 : ℤ) ∣ a m - r :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact sub_eq_zero.mpr h)
    omega
  refine ⟨hmod3 _ 2 (by omega) ?_, hmod3 _ 0 (by omega) ?_, hmod3 _ 2 (by omega) ?_,
    hmod3 _ 1 (by omega) ?_, hmod3 _ 2 (by omega) ?_, hmod3 _ 2 (by omega) ?_⟩
  · simpa using (res 0 (by omega)).trans (by decide)
  · exact (res 1 (by omega)).trans (by decide)
  · exact (res 2 (by omega)).trans (by decide)
  · exact (res 3 (by omega)).trans (by decide)
  · exact (res 4 (by omega)).trans (by decide)
  · exact (res 5 (by omega)).trans (by decide)

end OMA.P_oeis_a371710

theorem OMA.solution : type_of% @OMA.S_oeis_a371710.main :=
  OMA.P_oeis_a371710.main_proved
