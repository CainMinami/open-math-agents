import OMAStatements.S_mo_231469_c2

open OMA.S_mo_231469_c2 MeasureTheory

private theorem splitEnergy (f : ℝ → ℝ) (a b : ℝ) (h : a < b) :
    (deriv f b - deriv f a)^2 / (b-a) + detail f a b =
    (deriv f ((a+b)/2) - deriv f a)^2 / ((a+b)/2-a) +
    (deriv f b - deriv f ((a+b)/2))^2 / (b-(a+b)/2) := by
  unfold detail
  rw [show (a+b)/2-a = (b-a)/2 by ring, show b-(a+b)/2 = (b-a)/2 by ring]
  have hp := sub_pos.mpr h
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_231469_c2.main := by
  intro f hf a b hab
  have hd : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have hc := hd.continuous_deriv le_rfl
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun x => (deriv (deriv f) x)^2) volume u v :=
    fun u v => (hc.pow 2).intervalIntegrable u v
  have pos : ∀ n, 0 ≤ level f a b n := by
    intro n
    induction n generalizing a b with
    | zero =>
      rw [level, detail]
      exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
    | succ n ih =>
      rw [level]
      exact add_nonneg (ih a _ (by linarith)) (ih _ b (by linarith))
  have bound : ∀ n, (deriv f b - deriv f a)^2 / (b-a) +
      (∑ i ∈ Finset.range n, level f a b i) ≤
      ∫ x in a..b, (deriv (deriv f) x)^2 := by
    clear pos
    intro n
    induction n generalizing a b with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      let c := (deriv f b - deriv f a) / (b-a)
      have ht := intervalIntegral.integral_mono_on (f := fun x => 2*c * deriv (deriv f) x - c^2) hab.le
        (((continuous_const.mul hc).sub continuous_const :
          Continuous (fun x => 2*c * deriv (deriv f) x - c^2)).intervalIntegrable a b)
        (hi a b) (fun x _ => by nlinarith [sq_nonneg (deriv (deriv f) x - c)])
      rw [intervalIntegral.integral_sub (f := fun x => 2*c * deriv (deriv f) x) (g := fun _ => c^2)
            ((continuous_const.mul hc).intervalIntegrable a b)
            intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul, intervalIntegral.integral_deriv_eq_sub
            (fun x _ => hd.differentiable one_ne_zero x) (hc.intervalIntegrable a b)] at ht
      refine le_trans (le_of_eq ?_) ht
      dsimp [c]
      have hp := sub_pos.mpr hab
      field_simp
      <;> ring
    | succ n ih =>
      let m := (a+b)/2
      have hl := ih a m (by dsimp [m]; linarith)
      have hr := ih m b (by dsimp [m]; linarith)
      rw [Finset.sum_range_succ', level]
      simp only [level, Finset.sum_add_distrib]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a m) (hi m b)]
      dsimp [m] at *
      linarith only [hl, hr, splitEnergy f a b hab]
  have hb := fun n => le_sub_iff_add_le'.mpr (bound n)
  exact ⟨summable_of_sum_range_le pos hb,
    le_sub_iff_add_le'.mp (Real.tsum_le_of_sum_range_le pos hb)⟩
