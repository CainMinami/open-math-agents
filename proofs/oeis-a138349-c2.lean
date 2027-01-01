import OMAStatements.S_oeis_a138349_c2

open OMA.S_oeis_a138349_c2 Real MeasureTheory

namespace TraceMoments

private lemma swapRect (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) :
    (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..2 * π, f x y) =
      ∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..π, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma foldPeriod (f : ℝ → ℝ) (hf : Continuous f)
    (hs : ∀ x, f (2 * π - x) = f x) :
    (∫ x in (0 : ℝ)..2 * π, f x) = 2 * ∫ x in (0 : ℝ)..π, f x := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2 * π)
  simp only [hs, sub_zero, show 2 * π - π = π by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π)), ← h, two_mul]

private lemma fullPeriod (f : ℝ → ℝ) (hp : Function.Periodic f (2 * π))
    (t : ℝ) : (∫ x in (0 : ℝ)..2 * π, f (x + t)) = ∫ x in (0 : ℝ)..2 * π, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) t]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

private lemma doubleAngle (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (hs : ∀ x, f (2 * π - x) = f x) (t : ℝ) :
    (∫ x in (0 : ℝ)..π, f (2 * x + t)) = ∫ x in (0 : ℝ)..π, f x := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [intervalIntegral.mul_integral_comp_mul_add, mul_zero, zero_add,
    add_comm (2 * π) t, ← foldPeriod f hf hs]
  simpa only [zero_add] using hp.intervalIntegral_add_eq t 0

private lemma shiftInner (k : ℕ) (y : ℝ) :
    2 * (∫ x in (0 : ℝ)..π, integrand k (x + y) (x - y)) =
      ∫ u in (0 : ℝ)..2 * π, integrand k (2 * y + u) u := by
  have hs : ∀ x, integrand k (2 * π - x + y) (2 * π - x - y) =
      integrand k (x + y) (x - y) := by
    intro x
    rw [show 2 * π - x + y = 2 * π - (x - y) by ring,
        show 2 * π - x - y = 2 * π - (x + y) by ring]
    simp only [integrand, cos_two_pi_sub, sin_two_pi_sub, neg_sq]
    rw [add_comm (2 * cos (x - y)), ← neg_sub (2 * cos (x + y)) (2 * cos (x - y)), neg_sq]
    ring
  rw [← foldPeriod (fun x => integrand k (x + y) (x - y))
    (by unfold integrand; fun_prop) hs]
  have hp : Function.Periodic (fun u => integrand k (2 * y + u) u) (2 * π) := by
    intro u
    simp only [integrand, ← add_assoc, cos_add_two_pi, sin_add_two_pi]
  simpa only [show ∀ x : ℝ, 2 * y + (x + -y) = x + y from fun x => by ring,
    sub_eq_add_neg] using fullPeriod _ hp (-y)

/-- 先把内层积分延拓到整周期，平移后交换积分次序，
    再用倍角代换消去另一变量的平移。 -/
private lemma rotate (k : ℕ) :
    (∫ y in (0 : ℝ)..π, ∫ x in (0 : ℝ)..π, integrand k (x + y) (x - y)) =
      ∫ y in (0 : ℝ)..π, ∫ x in (0 : ℝ)..π, integrand k y x := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  simp_rw [shiftInner]
  have h (y : ℝ) : 2 * (∫ x in (0 : ℝ)..π, integrand k y x) =
      ∫ x in (0 : ℝ)..2 * π, integrand k y x := by
    symm
    apply foldPeriod
    · unfold integrand; fun_prop
    · intro x; simp only [integrand, cos_two_pi_sub, sin_two_pi_sub, neg_sq]
  simp_rw [h]
  rw [swapRect (fun y u => integrand k (2 * y + u) u)
        (by unfold Function.uncurry integrand; fun_prop),
      swapRect (integrand k) (by unfold Function.uncurry integrand; fun_prop)]
  apply intervalIntegral.integral_congr
  intro u _
  apply doubleAngle (fun x => integrand k x u)
  · unfold integrand; fun_prop
  · intro x; simp only [integrand, cos_add_two_pi, sin_add_two_pi]
  · intro x; simp only [integrand, cos_two_pi_sub, sin_two_pi_sub, neg_sq]

private noncomputable def w (k : ℕ) (x : ℝ) := (2 * cos x) ^ k * sin x ^ 2

private noncomputable def moment (k : ℕ) := ∫ x in (0 : ℝ)..π, w k x

private lemma expand (k : ℕ) (x y : ℝ) :
    integrand k (x + y) (x - y) =
      w (k + 4) x * w k y + w k x * w (k + 4) y -
      w (k + 2) x * (2 * w (k + 2) y) := by
  have h₁ : 2 * cos (x + y) + 2 * cos (x - y) = (2 * cos x) * (2 * cos y) := by
    rw [cos_add, cos_sub]; ring
  have h₂ : 2 * cos (x + y) - 2 * cos (x - y) = -4 * sin x * sin y := by
    rw [cos_add, cos_sub]; ring
  have h₃ : sin (x + y) * sin (x - y) = cos y ^ 2 - cos x ^ 2 := by
    rw [sin_add, sin_sub, ← sq_sub_sq, mul_pow, mul_pow, sin_sq, sin_sq]
    ring
  unfold integrand w
  rw [h₁, h₂, mul_pow _ _ k, mul_assoc _ (sin (x + y) ^ 2),
    ← mul_pow (sin (x + y)) (sin (x - y)), h₃]
  ring

private lemma integrateThree (i j k : ℕ) (p q r : ℝ) :
    (∫ x in (0 : ℝ)..π, w i x * p + w j x * q - w k x * r) =
      moment i * p + moment j * q - moment k * r := by
  have hw (m : ℕ) (c : ℝ) : IntervalIntegrable (fun x => w m x * c) volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold w
    fun_prop
  rw [intervalIntegral.integral_sub ((hw i p).add (hw j q)) (hw k r),
    intervalIntegral.integral_add (hw i p) (hw j q)]
  simp only [intervalIntegral.integral_mul_const, moment]

private lemma determinant (k : ℕ) :
    a k = 4 / π ^ 2 * (moment k * moment (k + 4) - moment (k + 2) ^ 2) := by
  unfold a
  rw [← rotate]
  simp_rw [expand, integrateThree]
  have reorder (y : ℝ) :
      moment (k + 4) * w k y + moment k * w (k + 4) y -
        moment (k + 2) * (2 * w (k + 2) y) =
      w k y * moment (k + 4) + w (k + 4) y * moment k -
        w (k + 2) y * (2 * moment (k + 2)) := by ring
  simp_rw [reorder, integrateThree]
  ring

private lemma oddMoment (n : ℕ) : moment (2 * n + 1) = 0 := by
  have hs (x : ℝ) : w (2 * n + 1) (π - x) = -w (2 * n + 1) x := by
    unfold w
    rw [cos_pi_sub, sin_pi_sub, mul_neg, Odd.neg_pow (show Odd (2 * n + 1) from ⟨n, rfl⟩),
      neg_mul]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (w (2 * n + 1)) π
  simp only [hs, sub_self, sub_zero, intervalIntegral.integral_neg] at h
  unfold moment
  linarith

private lemma cosStep (n : ℕ) :
    (∫ x in (0 : ℝ)..π, cos x ^ (2 * n + 2)) =
    (2 * (n : ℝ) + 1) / (2 * n + 2) * ∫ x in (0 : ℝ)..π, cos x ^ (2 * n) := by
  rw [integral_cos_pow]
  simp

private lemma cosMoment (n : ℕ) :
    (2 : ℝ) ^ (2 * n) * (∫ x in (0 : ℝ)..π, cos x ^ (2 * n)) =
      (n.centralBinom : ℝ) * π := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n : ℝ) + 1) * (↑(n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.mul_succ, pow_add, cosStep]
    calc
      _ = (2 * (2 * (n : ℝ) + 1) / (n + 1)) *
          (2 ^ (2 * n) * (∫ x in (0 : ℝ)..π, cos x ^ (2 * n))) := by
            field_simp
      _ = _ := by
        rw [ih]
        field_simp
        linear_combination -h

private lemma evenMoment (n : ℕ) : moment (2 * n) = π / 2 * catalan n := by
  have h (x : ℝ) : w (2 * n) x =
      2 ^ (2 * n) * (cos x ^ (2 * n) - cos x ^ (2 * n + 2)) := by
    unfold w
    rw [sin_sq, mul_pow, pow_add]
    ring
  have hc : ((n : ℝ) + 1) * catalan n = (n.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold moment
  simp_rw [h]
  have hi (m : ℕ) : IntervalIntegrable (fun x => cos x ^ m) volume 0 π :=
    (continuous_cos.pow m).intervalIntegrable 0 π
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi (2 * n)) (hi (2 * n + 2)), cosStep]
  calc
    _ = (2 ^ (2 * n) * (∫ x in (0 : ℝ)..π, cos x ^ (2 * n))) / (2 * n + 2) := by
      field_simp
      ring
    _ = _ := by
      rw [cosMoment, ← hc]
      field_simp

end TraceMoments

open TraceMoments

theorem OMA.solution : type_of% @OMA.S_oeis_a138349_c2.main := by
  intro n
  constructor
  · rw [determinant, oddMoment, show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, oddMoment]
    ring
  · rw [determinant, show 2 * n + 4 = 2 * (n + 2) by omega,
      show 2 * n + 2 = 2 * (n + 1) by omega, evenMoment, evenMoment, evenMoment]
    field_simp [Real.pi_ne_zero]
    ring
