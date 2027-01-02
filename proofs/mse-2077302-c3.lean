import OMAStatements.S_mse_2077302_c3

/-!
Disproof of the piecewise-linearity conjecture `OMA.S_mse_2077302_c3.main`.

For the parameters `V = 20`, `W = 6`, `p = 7`, `h = 5`, we construct a regular
simultaneous solution `(X₀, Y₀)` where `X₀ w = some 0` on `[0, 6]` and
`Y₀ v = some (min (max ((v - 9) / 2) 0) 4)` on `[7, 20]` (and `none` on
`[0, 7)`). Both objectives are strictly positive and uniquely maximized on
their entire interiors `[0, 6)` and `(7, 20]`, both functions are monotone and
continuous on their feasible domains, yet `Y₀` takes values `1, 4, 4` at
`v = 11, 17, 20`, which is incompatible with `max (a + b * v) 0` for any real
constants `a, b`.
-/

namespace OMA.P_mse_2077302_c3

open Set MeasureTheory OMA.S_mse_2077302_c3

noncomputable section

def yVal (v : ℝ) : ℝ :=
  min (max ((v - 9) / 2) 0) 4

def X₀ (_ : ℝ) : Option ℝ :=
  some 0

def Y₀ (v : ℝ) : Option ℝ :=
  if 7 ≤ v then some (yVal v) else none

def sGain (x w v : ℝ) : ℝ :=
  max (yVal v + 2 - x - w) 0

lemma sGain_cont (x w : ℝ) {s : Set ℝ} : ContinuousOn (sGain x w) s := by
  unfold sGain yVal
  fun_prop

lemma opt_zero {F : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (h : ∀ t ≥ 0, F t = 0) : StrictOptimal F z :=
  ⟨hz, fun t ht => by rw [h t ht, h z hz], fun ⟨t, ht, hp⟩ => absurd (h t ht) hp.ne'⟩

lemma opt_lt {F : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (h : ∀ t ≥ 0, t ≠ z → F t < F z) :
    StrictOptimal F z :=
  ⟨hz, fun t ht => (eq_or_ne t z).elim (fun e => e ▸ le_rfl) fun e => (h t ht e).le, fun _ => h⟩

lemma feasibleY_iff (v : ℝ) : FeasibleY 6 7 5 X₀ v ↔ 7 ≤ v :=
  ⟨fun ⟨_, _, _, _, _, hx, _, _⟩ => by cases hx; linarith,
    fun _ => ⟨0, le_rfl, 0, by norm_num, 0, rfl, by norm_num, by linarith⟩⟩

lemma gc_eval (y v : ℝ) (hy : 0 ≤ y) :
    Gc 6 7 5 X₀ y v = 1 / 6 * (min 6 (y + 2) * max (v - 7 - y) 0) := by
  have h : ∀ w, (if 0 ≤ y + 7 - 5 - 0 - w then max (0 + v - 7 - y) 0 else 0) =
      (Iic (y + 2)).indicator (fun _ => max (v - 7 - y) 0) w := fun w => by
    simp [indicator, show y + 7 - 5 = y + 2 by ring]
  simp only [Gc, X₀, h]
  rw [setIntegral_indicator measurableSet_Iic, ← Ici_inter_Iic, inter_assoc, Iic_inter_Iic,
    Ici_inter_Iic, setIntegral_const,
    Real.volume_real_Icc_of_le (le_min (by norm_num) (by linarith)), sub_zero, smul_eq_mul]

lemma buyer_opt (v : ℝ) (hv : 7 ≤ v) :
    StrictOptimal (fun t => Gc 6 7 5 X₀ t v) (yVal v) ∧
      (7 < v → 0 < Gc 6 7 5 X₀ (yVal v) v) := by
  have h0 : 0 ≤ yVal v := le_min (le_max_right _ _) (by norm_num)
  rcases hv.eq_or_lt with rfl | hv
  · refine ⟨opt_zero h0 fun t ht => ?_, fun h => (lt_irrefl _ h).elim⟩
    rw [gc_eval t 7 ht, max_eq_right (by linarith), mul_zero, mul_zero]
  have h1 : yVal v < v - 7 :=
    (min_le_left _ _).trans_lt (max_lt (by linarith) (by linarith))
  have hpos : 0 < Gc 6 7 5 X₀ (yVal v) v := by
    rw [gc_eval _ v h0, max_eq_left (by linarith)]
    exact mul_pos (by norm_num) (mul_pos (lt_min (by norm_num) (by linarith)) (by linarith))
  refine ⟨opt_lt h0 fun t ht hne => ?_, fun _ => hpos⟩
  rcases le_or_gt (v - 7 - t) 0 with hm | hm
  · rwa [gc_eval t v ht, max_eq_right hm, mul_zero, mul_zero]
  rw [gc_eval t v ht, gc_eval _ v h0, max_eq_left hm.le, max_eq_left (by linarith)]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have a := mul_le_mul_of_nonneg_right (min_le_right 6 (t + 2)) hm.le
  have b := mul_le_mul_of_nonneg_right (min_le_left 6 (t + 2)) hm.le
  unfold yVal at hne ⊢
  rcases le_total v 9 with h | h
  · rw [max_eq_right (show (v - 9) / 2 ≤ 0 by linarith),
      min_eq_left (show (0 : ℝ) ≤ 4 by norm_num)] at hne ⊢
    rw [show min (6 : ℝ) (0 + 2) = 2 by norm_num]
    nlinarith [mul_self_pos.2 hne, mul_nonneg ht (sub_nonneg.2 h)]
  rw [max_eq_left (show 0 ≤ (v - 9) / 2 by linarith)] at hne ⊢
  rcases le_total v 17 with h' | h'
  · rw [min_eq_left (show (v - 9) / 2 ≤ 4 by linarith)] at hne ⊢
    rw [min_eq_right (show (v - 9) / 2 + 2 ≤ 6 by linarith)]
    nlinarith [mul_self_pos.2 (sub_ne_zero.2 hne)]
  rw [min_eq_right (show 4 ≤ (v - 9) / 2 by linarith)] at hne ⊢
  rw [show min (6 : ℝ) (4 + 2) = 6 by norm_num]
  rcases hne.lt_or_gt with h2 | h2
  · nlinarith [mul_pos (sub_pos.2 h2) (show 0 < v - 13 - t by linarith)]
  · linarith

lemma gs_eval (x w : ℝ) (hx : 0 ≤ x) :
    Gs 20 7 5 Y₀ x w = 1 / 20 * ∫ v in (7 : ℝ)..20, sGain x w v := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, Gs,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 7))]
  · congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have : yVal v ≤ v - 7 :=
      (min_le_left _ _).trans (max_le (by linarith [hv.1]) (by linarith [hv.1]))
    simp [Y₀, sGain, hv.1, show 0 ≤ v + x - 7 - yVal v by linarith,
      show yVal v + 7 - 5 = yVal v + 2 by ring]
  · intro v hv
    have : ¬7 ≤ v := fun h => hv.2 ⟨h, hv.1.2⟩
    simp [Y₀, this]

lemma seller_opt (w : ℝ) (hw : w ≤ 6) :
    StrictOptimal (fun t => Gs 20 7 5 Y₀ t w) 0 ∧
      (w < 6 → 0 < Gs 20 7 5 Y₀ 0 w) := by
  rcases hw.eq_or_lt with rfl | hw
  · refine ⟨opt_zero le_rfl fun t ht => ?_, fun h => (lt_irrefl _ h).elim⟩
    have h0 : ∀ v, sGain t 6 v = 0 := fun v =>
      max_eq_right (by linarith [show yVal v ≤ 4 from min_le_right _ _])
    simp [gs_eval t 6 ht, h0]
  have h19 : ∀ t, sGain t w 19 = max (6 - t - w) 0 := fun t => by norm_num [sGain, yVal]
  refine ⟨opt_lt le_rfl fun t ht hne => ?_, fun _ => ?_⟩
  · have := ht.lt_of_ne' hne
    rw [gs_eval t w ht, gs_eval 0 w le_rfl]
    refine mul_lt_mul_of_pos_left
      (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
        (sGain_cont _ _) (sGain_cont _ _) (fun _ _ => max_le_max (by linarith) le_rfl)
        ⟨19, by norm_num, ?_⟩) (by norm_num)
    rw [h19, h19, max_eq_left (show 0 ≤ 6 - 0 - w by linarith)]
    exact max_lt (by linarith) (by linarith)
  · rw [gs_eval 0 w le_rfl]
    refine mul_pos (by norm_num) (intervalIntegral.integral_pos (by norm_num) (sGain_cont _ _)
      (fun _ _ => le_max_right _ _) ⟨19, by norm_num, ?_⟩)
    rw [h19]
    exact lt_max_of_lt_left (by linarith)

lemma counterexample_regular : IsRegularSolution 20 6 7 5 X₀ Y₀ := by
  have hY : ∀ v y, Y₀ v = some y → yVal v = y := fun v y h => by
    simp [Y₀] at h
    exact h.2
  refine ⟨fun w hw => ?_, fun v _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hfx : FeasibleX 20 7 5 Y₀ w :=
      ⟨0, le_rfl, 20, by norm_num, 4, by norm_num [Y₀, yVal], by norm_num, by linarith [hw.2]⟩
    exact ⟨fun h => (h hfx).elim, fun _ => ⟨0, rfl, (seller_opt w hw.2).1,
      fun ⟨_, hw', hlt, _⟩ => (seller_opt w hw.2).2 (hlt.trans_le hw'.2)⟩⟩
  · refine ⟨fun h => if_neg (mt (feasibleY_iff v).2 h), fun h => ?_⟩
    have hv := (feasibleY_iff v).1 h
    exact ⟨_, if_pos hv, (buyer_opt v hv).1, fun ⟨v', _, hlt, h'⟩ =>
      (buyer_opt v hv).2 (((feasibleY_iff v').1 h').trans_lt hlt)⟩
  · exact ⟨0, by norm_num, 0, rfl, (seller_opt 0 (by norm_num)).2 (by norm_num)⟩
  · exact ⟨11, by norm_num, _, if_pos (by norm_num), (buyer_opt 11 (by norm_num)).2 (by norm_num)⟩
  · rintro _ _ _ _ _ _ _ ⟨⟩ ⟨⟩
    exact le_rfl
  · intro _ _ _ _ hle _ _ h₁ h₂
    rw [← hY _ _ h₁, ← hY _ _ h₂]
    unfold yVal
    gcongr
  · exact ⟨0, continuous_zero, fun _ _ _ h => by cases h; rfl⟩
  · exact ⟨yVal, by unfold yVal; fun_prop, fun _ _ _ h => (hY _ _ h).symm⟩

end

end OMA.P_mse_2077302_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2077302_c3.main) := by
  intro hmain
  obtain ⟨a, b, _, _, _, hY⟩ :=
    hmain 20 6 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
      OMA.P_mse_2077302_c3.counterexample_regular
  have h : ∀ v : ℝ, 7 ≤ v → v ≤ 20 → OMA.P_mse_2077302_c3.yVal v = max (a + b * v) 0 :=
    fun v h7 h20 => hY v ⟨by linarith, h20⟩ _ (if_pos h7)
  have h11 := h 11 (by norm_num) (by norm_num)
  have h17 := h 17 (by norm_num) (by norm_num)
  have h20 := h 20 (by norm_num) (by norm_num)
  norm_num [OMA.P_mse_2077302_c3.yVal] at h11 h17 h20
  simp only [max_def] at h11 h17 h20
  split_ifs at h11 h17 h20 <;> linarith
