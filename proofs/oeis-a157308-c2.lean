import OMAStatements.S_oeis_a157308_c2

open PowerSeries
private abbrev K := ZMod 2

private theorem sqCoeff (A : K⟦X⟧) (n : ℕ) :
    coeff (2*n) (A^2) = coeff n A := by
  have h : map (frobenius K 2) (expand 2 (by decide) A) = A^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  rw [← h, coeff_map, coeff_expand_mul]
  exact (show ∀ x : K, x ^ 2 = x by decide) _

private theorem identity (A F : K⟦X⟧) (a1 : coeff 1 A = 1) (f0 : coeff 0 F = 1)
    (ha : ∀ k : ℕ, 1 ≤ k → coeff (2*k+1) A = 0)
    (hf : ∀ k : ℕ, 1 ≤ k → coeff (2*k) F = 0)
    (he : F = subst (X*F) A) : A^2 - A = X := by
  have hz : constantCoeff (X*F) = 0 := by simp
  have hs : HasSubst (X*F) := HasSubst.of_constantCoeff_zero hz
  have two : (2:K) = 0 := by decide
  have ad : derivative K A = 1 := by
    ext n
    rw [coeff_derivative]
    rcases n with _|n
    · simpa using a1
    rw [coeff_one, if_neg (by omega)]
    rcases (show ∃ k, n+1 = 2*k ∨ n+1 = 2*k+1 from ⟨(n+1)/2, by omega⟩) with ⟨k,h|h⟩
    · rw [h, ha k (by omega), zero_mul]
    · rw [h]
      push_cast
      rw [two, zero_mul, zero_add, show (1:K)+1 = 0 by decide, mul_zero]
  have fd := congrArg (derivative K) he
  rw [derivative_subst hs, ad, ← coe_substAlgHom hs, map_one, one_mul] at fd
  have fe : F = 1+X := by
    ext n
    rw [map_add, coeff_one, coeff_X]
    rcases n with _|n
    · simpa using f0
    rcases (show ∃ k, n+1 = 2*k ∨ n+1 = 2*k+1 from ⟨(n+1)/2, by omega⟩) with ⟨k,h|h⟩
    · rw [h, hf k (by omega), if_neg (by omega), if_neg (by omega), zero_add]
    · have hq := congrArg (coeff (2*k)) fd
      simp only [coeff_derivative, coeff_succ_X_mul, Nat.cast_mul, Nat.cast_ofNat,
        two, zero_mul, zero_add, mul_one] at hq
      rw [h, hq]
      by_cases hk : k = 0
      · subst k; simp [f0]
      rw [hf k (by omega), if_neg (by omega), if_neg (by omega), zero_add]
  have hu : IsUnit (coeff 1 (X*F)) := by rw [coeff_succ_X_mul 0, f0]; exact isUnit_one
  have eq : subst (X*F) (A^2 - A) = X*F := by
    rw [← coe_substAlgHom hs, map_sub, map_pow, coe_substAlgHom, ← he, fe]
    ring
  have back := congrArg (PowerSeries.subst ((X*F).substInvOfIsUnit hu)) eq
  rw [subst_comp_subst_apply hs (HasSubst.substInvOfIsUnit _ hu),
    subst_substInvOfIsUnit_right _ hz hu, X_subst] at back
  exact back

private theorem parity (A : K⟦X⟧) (a0 : coeff 0 A = 1) (a1 : coeff 1 A = 1)
    (ha : ∀ k : ℕ, 1 ≤ k → coeff (2*k+1) A = 0)
    (he : A^2 - A = X) (m : ℕ) :
    coeff m A = 1 ↔ m = 0 ∨ ∃ k : ℕ, m = 2^k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, a0]
    by_cases h1 : m = 1
    · subst m
      exact iff_of_true a1 (Or.inr ⟨0,rfl⟩)
    rcases (show ∃ k, m = 2*k ∨ m = 2*k+1 from ⟨m/2,by omega⟩) with ⟨k,h|h⟩
    · have hs := congrArg (coeff (2*k)) he
      rw [map_sub, sqCoeff, coeff_X, if_neg (by omega)] at hs
      rw [h, ← sub_eq_zero.mp hs, ih k (by omega)]
      constructor
      · rintro (hk|⟨j,hj⟩)
        · omega
        exact Or.inr ⟨j+1, by rw [hj, pow_succ, mul_comm]⟩
      · rintro (hk|⟨j,hj⟩)
        · omega
        cases j with
        | zero => rw [pow_zero] at hj; omega
        | succ j =>
          rw [pow_succ] at hj
          exact Or.inr ⟨j, by omega⟩
    · rw [h, ha k (by omega)]
      constructor
      · intro bad; exact (zero_ne_one bad).elim
      · rintro (hk|⟨j,hj⟩)
        · omega
        cases j with
        | zero => rw [pow_zero] at hj; omega
        | succ j => rw [pow_succ] at hj; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a157308_c2.main := by
  intro A F a0 a1 f0 _ ha hf he m
  let r := Int.castRingHom K
  have hs : HasSubst (X*F) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (X*F) = 0 by simp)
  have eq : map r F = subst (X * map r F) (map r A) := by
    have h := map_subst hs (h := r) A
    change map r (subst (X*F) A) = subst (map r (X*F)) (map r A) at h
    rw [← he, map_mul, map_X] at h
    exact h
  have aa : ∀ k : ℕ, 1 ≤ k → coeff (2*k+1) (map r A) = 0 :=
    fun k hk => by rw [coeff_map, ha k hk, map_zero]
  have ab : coeff 1 (map r A) = 1 := by rw [coeff_map, a1, map_one]
  have hi := identity (map r A) (map r F) ab (by rw [coeff_map, f0, map_one])
    aa (fun k hk => by rw [coeff_map, hf k hk, map_zero]) eq
  rw [← parity (map r A) (by rw [coeff_map, a0, map_one]) ab aa hi m, coeff_map]
  change _ ↔ ((coeff m A : ℤ) : ZMod 2) = 1
  rw [← sub_eq_zero (a := ((coeff m A : ℤ) : ZMod 2)), ← Int.cast_one (R := ZMod 2), ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega
