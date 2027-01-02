import OMAStatements.S_mo_171478_c2

namespace OMA.P_mo_171478_c2

open OMA.S_mo_171478_c2

theorem main :
    ∃ (H : Type) (normed : NormedAddCommGroup H),
      letI := normed
      ∃ innerSpace : InnerProductSpace ℝ H,
      letI := innerSpace
      ∃ _ : CompleteSpace H, ∃ f : H → H,
        boundedOnBalls f ∧ Continuous f ∧
        (∀ x y : H, x ≠ y → 0 < inner ℝ (f x - f y) (x - y)) ∧
        ¬ coercive f ∧ ¬ Function.Surjective f := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, Real.arctan, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    refine ⟨Real.pi / 2, fun x _ => ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan x), le_of_lt (Real.arctan_lt_pi_div_two x)⟩
  · exact Real.continuous_arctan
  · intro x y hxy
    change 0 < (x - y) * (Real.arctan x - Real.arctan y)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have ha : Real.arctan x < Real.arctan y := Real.arctan_strictMono hlt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr ha)
    · have ha : Real.arctan y < Real.arctan x := Real.arctan_strictMono hgt
      exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr ha)
  · intro hcoerc
    obtain ⟨R, hR⟩ := hcoerc 2
    let x : ℝ := max R 1
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hnorm : R ≤ ‖x‖ := by
      rw [Real.norm_eq_abs, abs_of_pos hx_pos]
      exact le_max_left R 1
    have hle := hR x hnorm
    change 2 ≤ x * Real.arctan x / ‖x‖ at hle
    rw [Real.norm_eq_abs, abs_of_pos hx_pos] at hle
    have hdiv : x * Real.arctan x / x = Real.arctan x := mul_div_cancel_left₀ _ hx_pos.ne'
    rw [hdiv] at hle
    have hlt : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 2
    have hlt : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith

end OMA.P_mo_171478_c2

theorem OMA.solution : type_of% @OMA.S_mo_171478_c2.main :=
  OMA.P_mo_171478_c2.main
