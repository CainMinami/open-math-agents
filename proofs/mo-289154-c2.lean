import OMAStatements.S_mo_289154_c2

open Bornology

private theorem supportForm {𝕜 E : Type} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (x : E) :
    ∃ f : E →ₗ[𝕜] 𝕜, ‖f x‖ = p x ∧ ∀ y, ‖f y‖ ≤ p y := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace 𝕜 E := { norm_smul_le := fun a b => (map_smul_eq_mul p a b).le }
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' 𝕜 x
  refine ⟨g.toLinearMap, ?_, fun y => ?_⟩
  · change ‖g x‖ = ‖x‖
    rw [hx, RCLike.norm_ofReal, abs_norm]
  · exact (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hg)

theorem OMA.solution : type_of% @OMA.S_mo_289154_c2.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h D hb hc hd x hx t ht ht'
    have ha : Absorbent ℝ D := absorbent_iff_forall_absorbs_singleton.mpr
      fun y => hd _ (isVonNBounded_singleton y)
    obtain ⟨f, hfx, hf⟩ := supportForm (gaugeSeminorm hb hc ha) x
    have hcont : Continuous f := by
      apply h
      intro B hB
      obtain ⟨r, hr, hsub⟩ := (hd B hB).exists_pos
      apply (NormedSpace.image_isVonNBounded_iff 𝕜).mpr
      refine ⟨r, fun y hy => (hf y).trans ?_⟩
      exact gauge_le_of_mem hr.le (hsub r (by simp [Real.norm_of_nonneg hr.le]) hy)
    have hx' : gauge D x ≤ 1 := by
      change gaugeSeminorm hb hc ha x ≤ 1
      rw [← hfx]
      exact (isClosed_le hcont.norm continuous_const).closure_subset_iff.mpr
        (fun y hy => (hf y).trans (gauge_le_one_of_mem hy)) hx
    apply setOfPred_gauge_lt_one_subset_self hc ha.zero_mem ha
    change gauge D (t • x) < 1
    rw [gauge_smul_of_nonneg ht]
    exact mul_lt_one_of_nonneg_of_lt_one_left ht ht' hx'
  · intro h f hf
    apply f.continuous_of_isClosed_ker
    apply isClosed_of_closure_subset
    intro x hx
    change f x = 0
    let p := (normSeminorm 𝕜 𝕜).comp f
    let q := p.restrictScalars ℝ
    by_contra hn
    have hr : 0 < p x / 2 := half_pos (norm_pos_iff.mpr hn)
    have hd : ∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs ℝ (p.ball 0 (p x / 2)) B := by
      intro B hB
      obtain ⟨r, hr'⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜).mp (hf B hB)
      exact (q.ball_zero_absorbs_ball_zero (r₂ := r + 1) hr).mono_right
        (fun y hy => q.mem_ball_zero.mpr ((hr' y hy).trans_lt (lt_add_one r)))
    have hs : (LinearMap.ker f : Set E) ⊆ p.ball 0 (p x / 2) := by
      intro y hy
      apply p.mem_ball_zero.mpr
      change ‖f y‖ < p x / 2
      rw [LinearMap.mem_ker.mp hy, norm_zero]
      exact hr
    have hm := h _ (p.balanced_ball_zero _) (p.convex_ball _ _) hd x
      (closure_mono hs hx) (1 / 2) (by norm_num) (by norm_num)
    have hlt : q ((1 / 2 : ℝ) • x) < q x / 2 := p.mem_ball_zero.mp hm
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hlt
    linarith
