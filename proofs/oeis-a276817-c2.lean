import OMAStatements.S_oeis_a276817_c2

open OMA.S_oeis_a276817_c2 Real

private lemma inverseCoord {R : ℝ} (h : 0 < R) (u : ℝ) :
    R*(displacement R u)^2 < 1 ∧ energyCoord R (displacement R u) = u := by
  let s := √(1 + 4*R*u^2)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 1 + 4*R*u^2 := Real.sq_sqrt (by positivity)
  have eq : 1 - R*(displacement R u)^2 = 2/(1+s) := by
    change 1 - R*(2*u/(1+s))^2 = _
    field_simp
    nlinarith
  constructor
  · exact sub_pos.mp (eq.symm ▸ (show 0 < 2/(1+s) by positivity))
  · unfold energyCoord
    rw [eq]
    change 2*u/(1+s)/(2/(1+s)) = u
    field_simp

private lemma rate {R : ℝ} (h : 0 < R) (b x : ℝ) :
    precession R b x =
      let q := displacement R (b * cos x)
      (-R) * (1 - √R*q)^2 / (1 + R*q^2) := by
  let q := displacement R (b * cos x)
  have hq : R*q^2 < 1 := (inverseCoord h (b * cos x)).1
  have e : 1 - R*q^2 = (1 - √R*q)*(1 + √R*q) := by
    nlinarith [congrArg (fun z : ℝ => z*q^2) (Real.sq_sqrt h.le)]
  have hn : 1 + √R*q ≠ 0 := right_ne_zero_of_mul (e ▸ (sub_pos.mpr hq).ne')
  have hr : √R ≠ 0 := by positivity
  have a : √(1/R) + q = (1 + √R*q)/√R := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp
  change -1 / (√(1/R) + q)^2 / OMA.S_oeis_a276817_c2.slope R q = -R * (1 - √R*q)^2 / (1 + R*q^2)
  unfold OMA.S_oeis_a276817_c2.slope
  rw [a, div_div_eq_mul_div, e]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a276817_c2.main := by
  intro R h
  refine ⟨?_, inverseCoord h, ?_⟩
  · intro q hq
    constructor
    · have hr : ‖R*q^2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hq
      have ht := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1/(2*R))
      have eq : 1/(2*R) * (R*q^2 / (1-R*q^2)^2) = (energyCoord R q)^2/2 := by
        unfold energyCoord
        have hn := (sub_pos.mpr hq).ne'
        field_simp
      rw [← eq]
      suffices (fun k : ℕ => 2 * vEven R k * q^(2*k)) =
          (fun k : ℕ => 1/(2*R) * ((k : ℝ) * (R*q^2)^k)) by rw [this]; exact ht
      funext k
      cases k with
      | zero => simp [vEven]
      | succ k =>
        simp only [vEven, Nat.succ_sub_one, Nat.cast_succ, mul_pow, pow_mul, pow_succ]
        field_simp
        ring
    · have hd := (hasDerivAt_id' q).div
        ((hasDerivAt_const q (1 : ℝ)).sub (((hasDerivAt_id' q).pow 2).const_mul R))
        (sub_pos.mpr hq).ne'
      convert hd using 1 <;> try rfl
      simp [OMA.S_oeis_a276817_c2.slope]
      ring
  · intro b _
    have hc : Continuous (precession R b) := by
      rw [show precession R b = _ from funext (rate h b)]
      unfold displacement
      fun_prop (disch := intro x; positivity)
    have hp (x : ℝ) : precession R b x + precession R b (x+π) = -2*R := by
      rw [rate h, rate h, Real.cos_add_pi, mul_neg]
      have neg (u : ℝ) : displacement R (-u) = -displacement R u := by
        simp [displacement, neg_div]
      rw [neg]
      dsimp only
      rw [neg_sq]
      field_simp
      nlinarith [congrArg (fun z : ℝ => z * (displacement R (b*cos x))^2) (Real.sq_sqrt h.le)]
    have shift := intervalIntegral.integral_comp_add_right (a := 0) (b := π) (precession R b) π
    rw [zero_add, ← two_mul] at shift
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2*π)), ← shift,
      ← intervalIntegral.integral_add (hc.intervalIntegrable 0 π)
        ((show Continuous (fun x => precession R b (x+π)) from hc.comp (continuous_id.add (continuous_const (y := π)))).intervalIntegrable 0 π)]
    simp_rw [hp]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
