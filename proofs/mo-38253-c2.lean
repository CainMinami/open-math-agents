import OMAStatements.S_mo_38253_c2

open Real OMA.S_mo_38253_c2

private theorem productBound {n : ℕ} (b : Fin n → ℝ) (s : Finset (Fin n)) (x : ℝ) :
    |∏ k ∈ s, 2 * cos (b k * x)| ≤ 2 ^ s.card := by
  rw [Finset.abs_prod]
  apply le_trans (b := ∏ _k ∈ s, (2 : ℝ))
  · apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro k _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_cos_le_one (b k * x)]
  · simp

private theorem variation {n : ℕ} (b : Fin n → ℝ) (s : Finset (Fin n)) (x y : ℝ) :
    |(∏ k ∈ s, 2 * cos (b k * x)) - (∏ k ∈ s, 2 * cos (b k * y))| ≤
      2 ^ s.card * (∑ k ∈ s, |b k|) * |x - y| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Finset.sum_insert hi, pow_succ]
    let P := fun z : ℝ => ∏ k ∈ s, 2 * cos (b k * z)
    have hc : |cos (b i * x) - cos (b i * y)| ≤ |b i| * |x - y| := by
      simpa only [← mul_sub, abs_mul] using abs_cos_sub_cos_le (b i * x) (b i * y)
    calc
      _ = |2 * (cos (b i * x) - cos (b i * y)) * P x +
          2 * cos (b i * y) * (P x - P y)| := by unfold P; congr 1; ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc
          _ ≤ 2 * (|b i| * |x - y|) * 2 ^ s.card +
              2 * 1 * (2 ^ s.card * (∑ k ∈ s, |b k|) * |x - y|) := by
            have hp : |P x| ≤ 2 ^ s.card := productBound b s x
            change |P x - P y| ≤ _ at ih
            have hy := abs_cos_le_one (b i * y)
            gcongr
          _ = _ := by ring

private theorem midpointEstimate (f : ℝ → ℝ) (hf : Continuous f) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|) (N : ℕ) (hN : 0 < N) :
    |(∫ x in -π..π, f x) / (2 * π) -
      (∑ j ∈ Finset.range N, f (-π + ((j : ℝ) + 1/2) * (2 * π / N))) / N|
    ≤ L * (π / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let d := 2 * π / N
  have hd : 0 < d := by unfold d; positivity
  let t := fun j : ℕ => -π + (j : ℝ) * d
  let m := fun j : ℕ => -π + ((j : ℝ) + 1/2) * d
  have step (j : ℕ) : t (j+1) - t j = d := by unfold t; push_cast; ring
  have cell (j : ℕ) :
      |(∫ x in t j..t (j+1), f x) - d * f (m j)| ≤ L * (π / N) * d := by
    have he : (∫ x in t j..t (j+1), f x - f (m j)) =
        (∫ x in t j..t (j+1), f x) - d * f (m j) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        smul_eq_mul, step]
    rw [← he, ← Real.norm_eq_abs]
    have ho : t j ≤ t (j+1) := by linarith [step j]
    have hb : ∀ x ∈ Set.uIoc (t j) (t (j+1)), ‖f x - f (m j)‖ ≤ L * (π / N) := by
      rw [Set.uIoc_of_le ho]
      intro x hx
      rw [Real.norm_eq_abs]
      refine (hlip x (m j)).trans (mul_le_mul_of_nonneg_left ?_ hL)
      have hm : m j = t j + d / 2 := by unfold m t; ring
      have hr : π / N = d / 2 := by unfold d; ring
      rw [hr, abs_le]
      constructor <;> linarith [hx.1, hx.2, step j]
    simpa only [step, abs_of_pos hd] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have ht : t N = π := by unfold t d; field_simp; ring
  have hz : t 0 = -π := by simp [t]
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := t) (n := N) (μ := MeasureTheory.volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [hz, ht] at hs
  let E := fun j : ℕ => (∫ x in t j..t (j+1), f x) - d * f (m j)
  have err : |∑ j ∈ Finset.range N, E j| ≤ L * (π / N) * (2 * π) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range N, L * (π / N) * d := Finset.sum_le_sum fun j _ => cell j
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold d; field_simp
  unfold E at err
  rw [Finset.sum_sub_distrib, hs, ← Finset.mul_sum] at err
  have hp : 0 < 2 * π := by positivity
  change |_ - (∑ j ∈ Finset.range N, f (m j)) / (N : ℝ)| ≤ _
  rw [show (∑ j ∈ Finset.range N, f (m j)) / (N : ℝ) =
      d * (∑ j ∈ Finset.range N, f (m j)) / (2 * π) by unfold d; field_simp,
      ← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr err

theorem OMA.solution : type_of% @OMA.S_mo_38253_c2.main := by
  intro n a c N hN
  refine midpointEstimate (integrand a c) ?_ _ ?_ ?_ N hN
  · unfold integrand
    fun_prop
  · positivity
  · intro x y
    simpa only [integrand, Finset.card_univ, Fintype.card_fin] using
      variation (fun k : Fin n => c * (a k : ℝ)) Finset.univ x y
