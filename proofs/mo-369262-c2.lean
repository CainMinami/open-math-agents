import OMAStatements.S_mo_369262_c2

open MeasureTheory OMA.S_mo_369262_c2

namespace Spread
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ξ : ℕ → Ω → ℝ)

theorem stable (f : ℝ → ℝ) (m : ℝ)
    (hc : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, |x - deriv f x - m| ≤ q * |x - m|)
    (law : ∀ (n : ℕ) (r : ℝ), μ.real {ω | r < |ξ n ω|} = μ.real {ω | r < |ξ 0 ω|}) :
    Concentrates μ ξ f m ↔ NoiseTail μ ξ := by
  obtain ⟨q, hq, h1, h⟩ := hc
  constructor
  · rintro ⟨C, D, hC, hD, H⟩
    refine ⟨C, D, hC, hD, fun l hl => ?_⟩
    have e := h m
    simp only [sub_self, abs_zero, mul_zero, abs_nonpos_iff] at e
    have d : deriv f m = 0 := by linarith
    simpa [path, d] using H m 1 (by decide) l hl
  rintro ⟨K, D, hK, hD, H⟩
  let A := K / (1 - q)
  have hp : 0 < 1 - q := by linarith
  have ha : 0 < A := div_pos hK hp
  have eq : A * (1 - q) = K := div_mul_cancel₀ K hp.ne'
  refine ⟨1 + A, D, by positivity, hD, fun x T hT l hl => ?_⟩
  let s := Real.sqrt (l + 1)
  let R := |x - m| + A * s
  have aux (n : ℕ) :
      μ.real {ω | R < |path f ξ x n ω - m|} ≤ D * n * Real.exp (-(l^2)) := by
    induction n with
    | zero =>
      have empty : {ω | R < |path f ξ x 0 ω - m|} = ∅ := by
        ext ω
        simp [path, R, show 0 ≤ A * s by unfold s; positivity]
      simp [empty]
    | succ n ih =>
      have sub : {ω | R < |path f ξ x (n+1) ω - m|} ⊆
          {ω | R < |path f ξ x n ω - m|} ∪ {ω | K * s < |ξ n ω|} := by
        intro ω hw
        change R < |path f ξ x (n+1) ω - m| at hw
        change R < |path f ξ x n ω - m| ∨ K * s < |ξ n ω|
        by_contra! bad
        apply (not_le.mpr hw)
        rw [path, add_sub_right_comm]
        refine (abs_add_le _ _).trans ((add_le_add
          ((h _).trans (mul_le_mul_of_nonneg_left bad.1 hq)) bad.2).trans ?_)
        unfold R
        nlinarith [mul_le_mul_of_nonneg_right h1.le (abs_nonneg (x - m)),
          congrArg (fun z : ℝ => z * s) eq]
      refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
      rw [law n (K * s)]
      refine (add_le_add ih (H l hl)).trans ?_
      push_cast
      exact le_of_eq (by ring)
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have rb : R ≤ (1 + A) * Real.sqrt (l + T + |x - m|^2) := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le (by linarith))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg |x - m|])) ha.le)
  refine (measureReal_mono (fun ω hw => lt_of_le_of_lt rb hw :
    {ω | (1 + A) * Real.sqrt (l + T + |x - m|^2) < |path f ξ x T ω - m|} ⊆
    {ω | R < |path f ξ x T ω - m|})).trans ((aux T).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < T)).mpr
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg l)]

theorem unstable (f : ℝ → ℝ) (m : ℝ)
    (he : ∃ q : ℝ, 1 < q ∧ ∀ x y, q * |x - y| ≤ |(x - deriv f x) - (y - deriv f y)|) :
    ¬ Concentrates μ ξ f m := by
  obtain ⟨q, hq, h⟩ := he
  rintro ⟨C, D, hC, hD, H⟩
  have hd : 0 < q - 1 := by linarith
  obtain ⟨T, ht⟩ := exists_nat_gt (3 * C / (q - 1))
  have ht0 : (0 : ℝ) < T := lt_trans (by positivity) ht
  have hT : 0 < T := by exact_mod_cast ht0
  have growth : 3 * C < q ^ T := by
    have b := one_add_mul_le_pow (a := q - 1) (by linarith) T
    rw [show 1 + (q - 1) = q by ring] at b
    linarith [(div_lt_iff₀ hd).mp ht]
  let l : ℝ := T * (2 * D + 1)
  have hl : 0 < l := by unfold l; positivity
  have tiny : D * T * Real.exp (-(l^2) / T) + D * T * Real.exp (-(l^2) / T) < 1 := by
    rw [neg_div, Real.exp_neg, ← add_mul, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _), one_mul]
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    rw [show l^2 / T = T * (2 * D + 1)^2 by unfold l; field_simp]
    nlinarith [mul_pos ht0 (sq_pos_of_pos hD), mul_pos ht0 hD]
  let r := Real.sqrt (l + T)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = l + T := Real.sq_sqrt (by positivity)
  have sep (ω : Ω) (n : ℕ) :
      q^n * r ≤ |path f ξ (m+r) n ω - path f ξ m n ω| := by
    induction n with
    | zero => simp [path, abs_of_pos hr]
    | succ n ih =>
      rw [path, path, add_sub_add_right_eq_sub, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ q)).trans (h _ _)
  let B := fun x : ℝ => {ω | C * Real.sqrt (l + T + |x - m|^2) < |path f ξ x T ω - m|}
  have cover : Set.univ ⊆ B (m+r) ∪ B m := by
    intro ω _
    simp only [B, Set.mem_union, Set.mem_ofPred_eq, add_sub_cancel_left, sub_self,
      abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero, abs_of_pos hr]
    by_contra! bad
    have upper : Real.sqrt (l + T + r^2) ≤ 2 * r :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have b := (sep ω T).trans (abs_sub_le (path f ξ (m+r) T ω) m (path f ξ m T ω))
    rw [abs_sub_comm m] at b
    have last : |path f ξ m T ω - m| ≤ C * r := bad.2
    linarith [bad.1.trans (mul_le_mul_of_nonneg_left upper hC.le),
      mul_lt_mul_of_pos_right growth hr]
  have total := (measureReal_mono (μ := μ) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add (H (m+r) T hT l hl) (H m T hT l hl)))
  rw [probReal_univ] at total
  exact tiny.not_ge total

end Spread

theorem OMA.solution : type_of% @OMA.S_mo_369262_c2.main := by
  intro Ω _ μ _ ξ _
  refine ⟨fun f m _ _ => Spread.stable μ ξ f m, fun f m _ _ => Spread.unstable μ ξ f m, ?_⟩
  intro a m ha hne law f
  have hm : IsMinOn f Set.univ m := by
    intro x _
    change a / 2 * (m - m)^2 ≤ a / 2 * (x - m)^2
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  have d (x : ℝ) : deriv f x = a * (x - m) := by
    unfold f
    rw [deriv_const_mul _ (by fun_prop), deriv_fun_pow (by fun_prop)]
    simp
    ring
  refine ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [and_iff_right hlt]
    apply Spread.stable μ ξ f m _ law
    refine ⟨|1 - a|, abs_nonneg _, abs_lt.mpr ⟨by linarith, by linarith⟩, fun x => ?_⟩
    rw [d, ← abs_mul, show x - a * (x - m) - m = (1 - a) * (x - m) by ring]
  · have hn : ¬ Concentrates μ ξ f m := by
      apply Spread.unstable
      refine ⟨|1 - a|, by rw [abs_of_neg (by linarith : 1 - a < 0)]; linarith, fun x y => ?_⟩
      rw [d, d, ← abs_mul, show (1 - a) * (x - y) =
        (x - a * (x - m)) - (y - a * (y - m)) by ring]
    simp [hn, hgt.not_gt]
