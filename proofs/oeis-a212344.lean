import OMAStatements.S_oeis_a212344

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a212344.main := by
  intro T A hT hAT
  let G : ℕ → ℚ⟦X⟧ := fun k => mk fun n => (catalan (k + n) : ℚ)
  have hG : ∀ k, G k = (catalan k : ℚ⟦X⟧) + X * G (k + 1) := fun k => by
    rw [← map_natCast C (catalan k)]
    ext (_ | n) <;> simp [G, add_assoc, add_comm 1, -map_natCast]
  have hD : ∀ n k, (X : ℚ⟦X⟧) ^ n ∣ T k * G (k + 1) - (4 * k + 2) * G k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro k
      have hc : (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k :=
        mul_left_cancel₀ (a := k + 1) (by omega) (by
          have h := Nat.succ_mul_centralBinom_succ k
          simp only [← succ_mul_catalan_eq_centralBinom] at h
          linear_combination h)
      replace hc := congrArg (Nat.cast : ℕ → ℚ⟦X⟧) hc
      have h := (hT k).2
      simp [map_ofNat] at h hc
      have u : IsUnit (4 * k + 6 : ℚ⟦X⟧) :=
        isUnit_iff_constantCoeff.2 (by simp [map_ofNat]; positivity)
      have v : (X : ℚ⟦X⟧) ∣ k + 2 + (4 * k + 2) * (X : ℚ⟦X⟧) - T k :=
        X_dvd_iff.2 (by simp [map_ofNat, show constantCoeff (T k) = k + 2 by simpa using (hT k).1])
      rw [← u.dvd_mul_left, pow_succ']
      convert mul_dvd_mul v (ih (k + 1)) using 1
      push_cast
      linear_combination G (k + 2) * h - (4 * k + 6) * (4 * k + 2) * hG k +
        (4 * k + 6) * (k + 2) * hG (k + 1) + (4 * k + 6) * hc
  have h0 : T 0 * G 1 - 2 * G 0 = 0 := by
    ext n
    simpa using X_pow_dvd_iff.1 (hD (n + 1) 0) n n.lt_succ_self
  have hq : G 0 ^ 2 * X + 1 = G 0 := by
    have h : map (Nat.castRingHom ℚ) catalanSeries = G 0 := by
      ext
      simp [G]
    simpa [h] using congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have hG1 : G 1 = G 0 ^ 2 := by
    refine mul_left_cancel₀ X_ne_zero ?_
    have h := hG 0
    simp at h
    linear_combination -h - hq
  have h2 : T 0 * G 0 = 2 := by
    refine mul_right_cancel₀ (b := G 0) (fun h => by simp [h] at hq) ?_
    rw [hG1] at h0
    linear_combination h0
  have hA : A = 5 * G 0 := by
    refine mul_right_cancel₀ (b := T 0) (fun h => by simpa [h] using (hT 0).1) ?_
    rw [map_ofNat] at hAT
    linear_combination hAT - 5 * h2
  rw [hA, map_ofNat, map_ofNat]
  refine ⟨?_, by linear_combination 25 * hq⟩
  ext n
  rw [← map_ofNat C, coeff_C_mul]
  simp [G, ← succ_mul_catalan_eq_centralBinom]
  field_simp
