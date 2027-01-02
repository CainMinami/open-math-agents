import OMAStatements.S_mo_128072_c2

open MvPolynomial Metric

theorem OMA.solution : type_of% @OMA.S_mo_128072_c2.main := by
  intro n p
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C
    refine ⟨N, fun M => ?_⟩
    let K := closedBall (0 : Fin n → ℝ) (M : ℝ) ∩ {x | (N : ℝ) ≤ ‖x‖}
    have compact : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have mem : ∀ x : Fin n → ℝ, (N : ℝ) < ‖x‖ → ‖x‖ < (M : ℝ) → x ∈ K := by
      intro x lo hi
      exact ⟨mem_closedBall.mpr (by simpa using hi.le), lo.le⟩
    by_cases ne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := compact.exists_isMinOn ne (continuous_eval p).continuousOn
      have pos : 0 < eval x p := by
        by_contra! h
        exact (hN.trans_le hx.2).not_ge (hC x h)
      obtain ⟨δ, lo, hi⟩ := exists_rat_btwn pos
      refine ⟨δ, by exact_mod_cast lo, fun q a b => ?_⟩
      rw [← eval_eq']
      exact hi.le.trans (hmin (mem _ a b))
    · exact ⟨1, one_pos, fun q a b => (ne ⟨_, mem _ a b⟩).elim⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun x hx => ?_⟩
    by_contra! lo
    obtain ⟨M, hi⟩ := exists_nat_gt ‖x‖
    obtain ⟨δ, pos, test⟩ := hN M
    let U := {y : Fin n → ℝ | (N : ℝ) < ‖y‖ ∧ ‖y‖ < (M : ℝ) ∧ eval y p < (δ : ℝ)}
    have op : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (continuous_eval p) continuous_const))
    have dense : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap (X := fun _ : Fin n => ℚ) (Y := fun _ => ℝ)
        (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
    have small : eval x p < (δ : ℝ) :=
      lt_of_le_of_lt hx (by exact_mod_cast pos)
    obtain ⟨q, a, b, c⟩ := dense.exists_mem_open op ⟨x, lo, hi, small⟩
    have h := test q a b
    rw [← eval_eq'] at h
    exact c.not_ge h
