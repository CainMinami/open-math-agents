import OMAStatements.S_oeis_a245658_c2
open PowerSeries OMA.S_oeis_a245658_c2

noncomputable section

private lemma reducePoly (n : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (polyA247031 n) = ((1 + X : (PowerSeries (ZMod 2)))^3)^(n+1) := by
  have hc : ∀ x : (ZMod 2), x^3 = x := by decide
  have hn : (-1 : (ZMod 2)) = 1 := by decide
  rw [polyA247031, map_pow, ← pow_mul, Nat.mul_comm 3, pow_mul]
  congr 1
  rw [add_comm (1 : (PowerSeries (ZMod 2))) X, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_C, map_pow, map_X, map_mul (Int.castRingHom (ZMod 2)), map_pow (Int.castRingHom (ZMod 2)), map_pow (Int.castRingHom (ZMod 2)), hc, map_neg, map_one, hn]
  simp [mul_comm]

private lemma fresh (p : ℕ) [Fact p.Prime] (f : PowerSeries (ZMod p)) :
    f ^ p = expand p (Fact.out : Nat.Prime p).ne_zero f := by
  have e : frobenius (ZMod p) p = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  have h := MvPowerSeries.map_frobenius_expand p (Fact.out : Nat.Prime p).ne_zero (f := f)
  rw [e] at h
  exact h.symm.trans (congrFun PowerSeries.map_id _)

private lemma shift {K : Type} [CommRing K] (f : PowerSeries K) (m : ℕ) :
    coeff (m+1) (f * X) = coeff m f := by
  simp

private def T : (PowerSeries (ZMod 2)) := (1 + X)^3 * X
private lemma tz : constantCoeff T = 0 := by simp [T]
private lemma ts : HasSubst T := HasSubst.of_constantCoeff_zero' tz

private lemma equation (b : ℕ → ℤ)
    (h : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1),
        coeff m (C (b n) * X ^ n * polyA247031 n)) = if m = 0 then 1 else 0) :
    subst T (PowerSeries.map (Int.castRingHom (ZMod 2)) (mk b) * X) = X := by
  ext m
  cases m with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, constantCoeff_X]
    exact constantCoeff_subst_eq_zero tz _ (by simp)
  | succ m =>
    rw [coeff_subst' ts, finsum_eq_sum_of_support_subset _ (s := Finset.range (m+1+1))]
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, coeff_one, Nat.succ_ne_zero, if_false, smul_zero, add_zero]
      have e := congrArg (Int.castRingHom (ZMod 2)) (h m)
      rw [map_sum] at e
      refine Eq.trans ?_ (e.trans ?_)
      · apply Finset.sum_congr rfl
        intro n _
        rw [shift, coeff_map, coeff_mk, smul_eq_mul, ← coeff_map, map_mul (PowerSeries.map (Int.castRingHom (ZMod 2))), map_mul (PowerSeries.map (Int.castRingHom (ZMod 2))),
          map_C, map_pow (PowerSeries.map (Int.castRingHom (ZMod 2))), map_X, reducePoly, mul_assoc, coeff_C_mul]
        unfold T
        rw [mul_pow, pow_succ X n, ← mul_assoc, shift, mul_comm (X ^ n)]
      · simp [coeff_X, apply_ite]
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra! hn
      apply hi
      dsimp only
      rw [T, mul_pow, coeff_mul_X_pow', if_neg (by omega), smul_zero]

private lemma cubeOne (u : (PowerSeries (ZMod 2))) (h : u^3 = 1) : u = 1 := by
  have e : (u - 1) * (u^2 + u + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp e with g | g
  · exact sub_eq_zero.mp g
  · have d := congrArg (constantCoeff : (PowerSeries (ZMod 2)) →+* (ZMod 2)) g
    simp only [map_add, map_pow, map_one, map_zero] at d
    exact False.elim ((show ∀ z : (ZMod 2), z^2 + z + 1 ≠ 0 by decide) _ d)

private lemma functional (f : (PowerSeries (ZMod 2))) (h : subst T (f^3 * X) = X) :
    f = 1 + f^4 * X := by
  rw [subst_mul ts, subst_pow ts, subst_X ts] at h
  let u : (PowerSeries (ZMod 2)) := subst T f
  change u^3 * T = X at h
  have e : u * (1+X) = 1 := by
    apply cubeOne
    apply mul_right_cancel₀ (show (X : (PowerSeries (ZMod 2))) ≠ 0 from X_ne_zero)
    rw [mul_pow, mul_assoc, one_mul]
    exact h
  have ex : X + (X : (PowerSeries (ZMod 2))) = 0 := by
    simpa only [map_add, map_one, map_zero, add_mul, one_mul, zero_mul] using congrArg (fun z : (ZMod 2) => C z * (X : (PowerSeries (ZMod 2))))
      (show (1 : (ZMod 2)) + 1 = 0 by decide)
  have eq : subst T f = subst T (1 + f^4 * X) := by
    have one : subst T (1 : (PowerSeries (ZMod 2))) = (1 : (PowerSeries (ZMod 2))) := by rw [← coe_substAlgHom ts, map_one]
    rw [subst_add ts, subst_mul ts, subst_pow ts, subst_X ts, one]
    show u = 1 + u^4 * T
    rw [show u^4 * T = u * X by rw [pow_succ', mul_assoc, h]]
    linear_combination e - u * ex
  have ht : IsUnit (coeff 1 T) := by
    rw [T, shift _ 0, coeff_zero_eq_constantCoeff]
    simp
  have hi := HasSubst.substInvOfIsUnit T ht
  have v := congrArg (subst (T.substInvOfIsUnit ht)) eq
  simp only [subst_comp_subst_apply ts hi, subst_substInvOfIsUnit_right T tz ht, X_subst] at v
  exact v

private lemma indexStep (m : ℕ) :
    (∃ k : ℕ, 3 * (m+1) + 1 = 4^k) ↔
      4 ∣ m ∧ ∃ k : ℕ, 3 * (m/4) + 1 = 4^k := by
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero => simp at h
    | succ k =>
      rw [pow_succ] at h
      exact ⟨by omega, k, by omega⟩
  · rintro ⟨hd, k, h⟩
    exact ⟨k+1, by rw [pow_succ]; omega⟩

private lemma parity (f : (PowerSeries (ZMod 2))) (h : f = 1 + f^4 * X) (n : ℕ) :
    coeff n f = 1 ↔ ∃ k : ℕ, 3 * n + 1 = 4^k := by
  have e : f^4 = expand 4 (by decide) f := by
    exact (pow_mul f 2 2).trans (by rw [fresh, fresh, ← expand_mul])
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have c := congrArg (coeff n) h
    rw [map_add] at c
    cases n with
    | zero =>
      simp [coeff_zero_eq_constantCoeff] at c
      rw [coeff_zero_eq_constantCoeff]
      exact iff_of_true c ⟨0, rfl⟩
    | succ m =>
      rw [coeff_one, if_neg (by omega), zero_add, shift, e, coeff_expand] at c
      rw [c, indexStep]
      split
      · next hd => simp only [hd, true_and, ih (m/4) (by omega)]
      · next hd => simp [hd]

theorem OMA.solution : type_of% @OMA.S_oeis_a245658_c2.main := by
  intro a b A B ha hb h hc n
  subst A B
  constructor
  · have g := equation b h
    rw [← hc, map_pow] at g
    have w := parity _ (functional _ g) n
    rw [coeff_map, coeff_mk] at w
    have v := ZMod.val_intCast (n := 2) (a n)
    change (↑(((Int.castRingHom (ZMod 2)) (a n)).val) : ℤ) = a n % 2 at v
    rw [← v, ← w]
    exact (show ∀ z : (ZMod 2), (z.val : ℤ) = 1 ↔ z = 1 by decide) _
  · have g := congrArg (PowerSeries.map (Int.castRingHom (ZMod 3))) hc
    rw [map_pow, fresh] at g
    have w := congrArg (coeff (3*n)) g
    rw [coeff_expand_mul, coeff_map, coeff_map, coeff_mk, coeff_mk] at w
    have v := congrArg (fun z : ZMod 3 => (z.val : ℤ)) w
    change (↑((a n : ZMod 3).val) : ℤ) = ↑((b (3*n) : ZMod 3).val) at v
    rw [ZMod.val_intCast, ZMod.val_intCast] at v
    exact iff_of_eq (congrArg (· = (2 : ℤ)) v)
