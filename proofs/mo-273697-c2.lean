import OMAStatements.S_mo_273697_c2

open PowerSeries OMA.S_mo_273697_c2
noncomputable section
namespace Iteration


/-- Successive approximations stabilize modulo successively higher powers of X. -/
private theorem fixed (T : (PowerSeries ℝ) → (PowerSeries ℝ))
    (ht : ∀ (n : ℕ) (u v : (PowerSeries ℝ)), X ^ n ∣ u - v → X ^ (n+1) ∣ T u - T v) :
    ∃ u, u = T u := by
  let f (n : ℕ) := T^[n] 0
  have step (n : ℕ) : f (n+1) = T (f n) := Function.iterate_succ_apply' _ _ _
  have stable (n m : ℕ) (hm : n ≤ m) : X ^ n ∣ f m - f n := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [step, step n]
        exact ht n _ _ (ih m (by omega))
  let u : (PowerSeries ℝ) := PowerSeries.mk fun i => coeff i (f (i+1))
  have hu (n : ℕ) : X ^ n ∣ u - f n := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := X_pow_dvd_iff.mp (stable (i+1) n hi) i (by omega)
    rw [map_sub, sub_eq_zero] at e
    rw [map_sub, show coeff i u = _ from coeff_mk _ _, e, sub_self]
  refine ⟨u, ?_⟩
  ext n
  have e := X_pow_dvd_iff.mp (ht n _ _ (hu n)) n (by omega)
  rw [map_sub, sub_eq_zero, ← step] at e
  exact (coeff_mk _ _).trans e.symm

private theorem lead : ∃ A : (PowerSeries ℝ), shiftedSine = X ^ 2 * A ∧ constantCoeff A ≠ 0 := by
  have hd : (X : (PowerSeries ℝ)) ^ 2 ∣ shiftedSine := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;> rw [shiftedSine, map_sub, coeff_rescale, PowerSeries.cos, coeff_mk] <;> norm_num [shiftedSine, coeff_rescale, PowerSeries.cos, coeff_one]
  obtain ⟨A, h⟩ := hd
  refine ⟨A, h, ?_⟩
  have e : coeff 2 shiftedSine = constantCoeff A := by
    rw [h, coeff_X_pow_mul A 2 0, coeff_zero_eq_constantCoeff_apply]
  rw [← e]
  norm_num [shiftedSine, coeff_rescale, PowerSeries.cos, coeff_one, Nat.factorial, Real.pi_ne_zero]

/-- Write g = X² A, A = a + X W and B = X (a + X v). After cancellation,
B(g) = B² gives 2a v = a W + X (A² v(g) - v²). -/
private theorem coordinate :
    ∃ B : (PowerSeries ℝ), constantCoeff B = 0 ∧ IsUnit (coeff 1 B) ∧
      B.subst shiftedSine = B ^ 2 := by
  obtain ⟨A, hg, ha⟩ := lead
  let a := constantCoeff A
  have hz : constantCoeff shiftedSine = 0 := by simp [hg]
  have hs := HasSubst.of_constantCoeff_zero' hz
  obtain ⟨W, hw⟩ : (X : (PowerSeries ℝ)) ∣ A - C a := X_dvd_iff.mpr (by simp [a])
  let b := (2*a)⁻¹
  let T (v : (PowerSeries ℝ)) : (PowerSeries ℝ) := C b * (C a * W + X * (A^2 * v.subst shiftedSine - v^2))
  have ht (n : ℕ) (u v : (PowerSeries ℝ)) (h : X ^ n ∣ u - v) : X ^ (n+1) ∣ T u - T v := by
    have d : (X : (PowerSeries ℝ)) ^ n ∣ u.subst shiftedSine - v.subst shiftedSine := by
      obtain ⟨w, hw'⟩ := h
      rw [← subst_sub hs, hw', subst_mul hs, subst_pow hs, subst_X hs]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) n) _
    unfold T
    rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    apply dvd_mul_of_dvd_right
    apply mul_dvd_mul_left
    rw [sub_sub_sub_comm, ← mul_sub, sq_sub_sq]
    exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right h _)
  obtain ⟨v, hv⟩ := fixed T ht
  have hb : 2 * C a * C b = (1 : (PowerSeries ℝ)) := by
    have e : 2*a*b = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) ha)
    simpa [map_ofNat] using congrArg (C (R := ℝ)) e
  have eq : 2 * C a * v = C a * W + X * (A^2 * v.subst shiftedSine - v^2) := by
    calc
      _ = 2 * C a * T v := congrArg (fun w : (PowerSeries ℝ) => 2 * C a * w) hv
      _ = _ := by unfold T; rw [← mul_assoc, hb, one_mul]
  refine ⟨X * (C a + X * v), by simp, ?_, ?_⟩
  · simpa [coeff_one_mul, a] using (isUnit_iff_ne_zero.mpr ha)
  · have hc : (C a).subst shiftedSine = C a := subst_C _
    rw [subst_mul hs, subst_X hs, subst_add hs, hc, subst_mul hs, subst_X hs]
    generalize v.subst shiftedSine = y at eq ⊢
    rw [hg]
    linear_combination (X : (PowerSeries ℝ))^2 * C a * hw - X^3 * eq


private theorem dilation (t : ℝ) :
    ∃ d : (HahnSeries ℝ ℝ) →+* (HahnSeries ℝ ℝ), ∀ (u : (HahnSeries ℝ ℝ)) (r : ℝ), (d u).coeff ((2 : ℝ)^t * r) = u.coeff r := by
  let f : ℝ →+ ℝ := AddMonoidHom.mulLeft ((2 : ℝ)^t)
  have hp : 0 < (2 : ℝ)^t := by positivity
  have hi : Function.Injective f := mul_right_injective₀ hp.ne'
  have hm : ∀ x y, f x ≤ f y ↔ x ≤ y := fun _ _ => mul_le_mul_iff_right₀ hp
  exact ⟨HahnSeries.embDomainRingHom f hi hm, fun _ _ => HahnSeries.embDomain_mk_coeff hi hm⟩

private theorem off (p : (PowerSeries ℝ)) (r : ℝ) (h : ¬ ∃ n : ℕ, (n : ℝ) = r) :
    (lift p).coeff r = 0 := by
  rw [lift, HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range h

private theorem double (p : (PowerSeries ℝ)) (r : ℝ) :
    (lift (p.subst ((X : (PowerSeries ℝ))^2))).coeff (2*r) = (lift p).coeff r := by
  by_cases hr : ∃ n : ℕ, (n : ℝ) = r
  · obtain ⟨n, rfl⟩ := hr
    rw [show 2*(n : ℝ) = ↑(2*n : ℕ) by push_cast; rfl, lift, lift,
      HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_subst_X_pow (by decide : 2 ≠ 0)]
    simp
  rw [off p r hr]
  by_cases h : ∃ n : ℕ, (n : ℝ) = 2*r
  · obtain ⟨n, hn⟩ := h
    have hn' : ¬ 2 ∣ n := by
      rintro ⟨m, rfl⟩
      push_cast at hn
      exact hr ⟨m, by linarith⟩
    rw [← hn, lift, HahnSeries.ofPowerSeries_apply_coeff,
      coeff_subst_X_pow (by decide : 2 ≠ 0), if_neg hn']
  exact off _ _ h

private theorem scale_ext (t : ℝ) (u v : (HahnSeries ℝ ℝ))
    (h : ∀ r : ℝ, u.coeff (2^t*r) = v.coeff (2^t*r)) : u = v := by
  ext r
  simpa [mul_div_cancel₀ _ (by positivity : (2 : ℝ)^t ≠ 0)] using h (r/2^t)

private theorem conjugate (B H : (PowerSeries ℝ)) (hb : constantCoeff B = 0)
    (hh : constantCoeff H = 0) (h₁ : B.subst H = X) (h₂ : H.subst B = X)
    (he : B.subst shiftedSine = B ^ 2) (p : (PowerSeries ℝ)) :
    PowerSeries.subst H (p.subst shiftedSine) =
      PowerSeries.subst ((X : (PowerSeries ℝ))^2) (p.subst H) := by
  obtain ⟨A, hg, _⟩ := lead
  have sg := HasSubst.of_constantCoeff_zero' (show constantCoeff shiftedSine = 0 by simp [hg])
  have sb := HasSubst.of_constantCoeff_zero' hb
  have sh := HasSubst.of_constantCoeff_zero' hh
  have sx := HasSubst.of_constantCoeff_zero' (show constantCoeff ((X : (PowerSeries ℝ))^2) = 0 by simp)
  have e : B.subst (shiftedSine.subst H) = (X : (PowerSeries ℝ))^2 := by
    rw [← subst_comp_subst_apply sg sh, he, subst_pow sh, h₁]
  have sk : HasSubst (shiftedSine.subst H) := by
    rw [← coe_substAlgHom sh]
    exact sg.comp sh
  rw [subst_comp_subst_apply sg sh, subst_comp_subst_apply sh sx, ← e,
    ← subst_comp_subst_apply sb sk, h₂, subst_X sk]

end Iteration

open Iteration

theorem OMA.solution : type_of% @OMA.S_mo_273697_c2.main := by
  obtain ⟨B, hb, hu, he⟩ := coordinate
  let H := B.substInvOfIsUnit hu
  have hh : constantCoeff H = 0 := constantCoeff_substInvOfIsUnit B hu
  have h₁ : B.subst H = X := subst_substInvOfIsUnit_right B hb hu
  have h₂ : H.subst B = X := subst_substInvOfIsUnit_left B hb hu
  choose D hd using dilation
  refine ⟨B, H, D, hb, hh, h₁, h₂, he, hd, ?_, ?_, ?_⟩
  · intro u
    ext r
    simpa using hd 0 u r
  · intro s t u
    apply scale_ext (s+t)
    intro r
    rw [hd, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc, hd, hd]
  · intro p
    rw [conjugate B H hb hh h₁ h₂ he]
    apply scale_ext 1
    intro r
    rw [hd, Real.rpow_one, double]

