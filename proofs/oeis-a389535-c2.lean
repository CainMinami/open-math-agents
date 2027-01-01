import OMAStatements.S_oeis_a389535_c2

open PowerSeries

private lemma cancel_argument {R : Type} [CommRing R] (P U V : PowerSeries R)
    (h0 : constantCoeff P = 0) (h1 : IsUnit (coeff 1 P))
    (hu : HasSubst U) (hv : HasSubst V)
    (e : subst U P = subst V P) : U = V := by
  have h (T : PowerSeries R) (ht : HasSubst T) :
      subst (subst T P) (P.substInvOfIsUnit h1) = T := by
    rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) ht,
      subst_substInvOfIsUnit_left P h0 h1, subst_X ht]
  exact (h U hu).symm.trans (by rw [e, h V hv])

theorem OMA.solution : type_of% @OMA.S_oeis_a389535_c2.main := by
  intro A a0 a1 eqn
  let r := Int.castRingHom (ZMod 5)
  let P := PowerSeries.map r A
  let U := X * A ^ 4 + X * A ^ 5
  have hu : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have hx : HasSubst ((X : PowerSeries ℤ) ^ 5) := HasSubst.X_pow (by decide)
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have fr : frobenius (ZMod 5) 5 = RingHom.id _ := by
    apply RingHom.ext
    intro x
    exact ZMod.pow_card x
  have reduce_subst (T : PowerSeries ℤ) (ht : HasSubst T) :
      PowerSeries.map r (subst T A) = subst (PowerSeries.map r T) P :=
    PowerSeries.map_subst (h := r) ht A
  have step : P ^ 5 = subst (X ^ 5) P := by
    have h : PowerSeries.map (frobenius (ZMod 5) 5) (expand 5 (by decide) P) = P ^ 5 :=
      MvPowerSeries.map_frobenius_expand 5 (by decide) (f := P)
    rw [← h, fr, expand_apply]
    ext n
    simp
  constructor
  · rw [map_pow, expand_apply, reduce_subst _ hx, map_pow, map_X]
    exact step
  · apply cancel_argument P
    · simp [P, ← coeff_zero_eq_constantCoeff, a0]
    · simp [P, a1]
    · apply HasSubst.of_constantCoeff_zero'
      simp
    · exact HasSubst.X_pow (by decide)
    · change subst (PowerSeries.map r U) (PowerSeries.map r A) = _
      rw [← reduce_subst _ hu, show subst U A = A ^ 5 from eqn, map_pow]
      exact step
