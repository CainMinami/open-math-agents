import OMAStatements.S_mo_191601_c2

open Polynomial

private theorem testRoot (p : ℤ[X]) {d : ℕ} (hd : 0 < d) {z : ℂ}
    (hz : IsPrimitiveRoot z d) (q : ℚ) :
    cyclotomic d ℚ ∣ p.map (algebraMap ℤ ℚ) - C q ↔ aeval z p = (q : ℂ) := by
  rw [cyclotomic_eq_minpoly_rat hz hd]
  have ev : aeval z (p.map (algebraMap ℤ ℚ) - C q) = aeval z p - (q : ℂ) := by
    rw [map_sub, aeval_C, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    rfl
  rw [← sub_eq_zero, ← ev]
  constructor
  · rintro ⟨b, h⟩
    rw [h, map_mul, minpoly.aeval, zero_mul]
  · exact minpoly.dvd ℚ z

theorem OMA.solution : type_of% @OMA.S_mo_191601_c2.main := by
  classical
  intro n hn f _ p
  constructor
  · rintro ⟨hs, ht⟩
    have hp (i : ℕ) : 0 ≤ p.coeff i := by
      by_cases hi : i ∈ p.support
      · exact hs i hi
      · simp only [mem_support_iff, not_not] at hi
        exact hi.ge
    refine ⟨hp, ?_, ?_⟩
    · intro z hz
      have hd := orderOf_dvd_of_pow_eq_one hz
      obtain ⟨q, hq⟩ := ht _ (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)
      exact ⟨q, (testRoot p (Nat.pos_of_dvd_of_pos hd hn) (IsPrimitiveRoot.orderOf z) q).mp hq⟩
    · intro ζ hζ
      let ι := Σ i : p.support, Fin (p.coeff i.val).toNat
      refine ⟨ι, inferInstance, inferInstance, ?_, ?_⟩
      · rw [eval_eq_sum, Polynomial.sum_def, ← Finset.sum_attach]
        simp [ι, Fintype.card_sigma, Int.toNat_of_nonneg (hp _)]
      · let D : ℂ →* (ι → ℂ) :=
          { toFun := fun z i => z ^ i.1.val
            map_one' := by ext i; simp
            map_mul' := by intro x y; ext i; simp [mul_pow] }
        let F := Units.map ((Matrix.diagonalRingHom ι ℂ).toMonoidHom.comp D)
        let u := Units.mk0 ζ (hζ.ne_zero hn.ne')
        refine ⟨F u, fun k => ?_⟩
        rw [← map_zpow]
        change Matrix.trace (Matrix.diagonal (fun i : ι => (↑(u ^ k) : ℂ) ^ i.1.val)) = _
        rw [Units.val_zpow_eq_zpow_val, Matrix.trace_diagonal, Fintype.sum_sigma,
          aeval_def, eval₂_eq_sum, Polynomial.sum_def]
        have hc (i : ℕ) : ((p.coeff i).toNat : ℂ) = (p.coeff i : ℂ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (hp i)]
        simp [u, nsmul_eq_mul, hc]
        exact Finset.sum_attach p.support (fun i => (p.coeff i : ℂ) * (ζ ^ k) ^ i)
  · rintro ⟨hp, hr, _⟩
    refine ⟨fun i _ => hp i, ?_⟩
    intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have hpos := Nat.pos_of_dvd_of_pos hdv hn
    have hz := Complex.isPrimitiveRoot_exp d hpos.ne'
    obtain ⟨m, hm⟩ := hdv
    obtain ⟨q, hq⟩ := hr _ (by rw [hm, pow_mul, hz.pow_eq_one, one_pow])
    exact ⟨q, (testRoot p hpos hz q).mpr hq⟩
