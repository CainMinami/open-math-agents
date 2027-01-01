import OMAStatements.S_mo_382944_c2

open MeasureTheory NormedSpace Metric Filter Topology

/-- 在最近点处取得等号的平方距离上界给出一阶接触条件。 -/
private theorem unitGrad {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsClosed s) (hne : s.Nonempty)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ∀ y, |φ y| = infDist y s)
    {x} (hx : x ∉ s) (hd : DifferentiableAt ℝ φ x) : ‖gradient φ x‖ = 1 := by
  obtain ⟨p, hp, he⟩ := hs.exists_infDist_eq_dist hne x
  have heq : |φ x| = ‖x - p‖ := (ha x).trans (he.trans (dist_eq_norm _ _))
  have hpos := (hs.notMem_iff_infDist_pos hne).mp hx
  have hm : IsLocalMin (fun y => ‖y - p‖ ^ 2 - φ y ^ 2) x := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (Filter.univ_mem)
    intro y _
    change ‖x - p‖ ^ 2 - φ x ^ 2 ≤ ‖y - p‖ ^ 2 - φ y ^ 2
    have hy : |φ y| ≤ ‖y - p‖ := by
      rw [ha, ← dist_eq_norm]
      exact infDist_le_dist_of_mem hp
    rw [← heq, sq_abs, sub_self, sub_nonneg, ← sq_abs (φ y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have h := hm.hasFDerivAt_eq_zero
    ((((hasFDerivAt_id x).sub_const p).norm_sq).sub (hd.hasFDerivAt.pow 2))
  have q := congrArg norm (sub_eq_zero.mp h)
  simp only [two_smul] at q
  simp [← two_smul ℝ, norm_smul] at q
  rw [gradient, LinearIsometryEquiv.norm_map]
  rw [← map_sub, innerSL_apply_norm, ← heq, ha] at q
  apply mul_left_cancel₀ (show 2 * infDist x s ≠ 0 by positivity)
  rw [mul_one]
  exact q.symm

private theorem normalError {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (v : E) : ‖NormedSpace.normalize v - u‖ ≤ 2 * ‖v - u‖ := by
  have h : ‖NormedSpace.normalize v - v‖ ≤ ‖v - u‖ := by
    by_cases hv : v = 0
    · simp [hv]
    calc
      _ = ‖(‖v‖ - 1) • NormedSpace.normalize v‖ := by
        rw [sub_smul, norm_smul_normalize, one_smul, norm_sub_rev]
      _ = |‖v‖ - ‖u‖| := by rw [norm_smul, norm_normalize hv, mul_one, Real.norm_eq_abs, hu]
      _ ≤ _ := abs_norm_sub_norm_le _ _
  rw [two_mul]
  have ht := dist_triangle (NormedSpace.normalize v) v u
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add h le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_382944_c2.main := by
  classical
  intro n Ω A f _ hne hf φ
  have hz := fun x => isClosed_frontier.mem_iff_infDist_zero (x := x) hne
  have ha : ∀ x, |φ x| = infDist x (frontier A) := by
    intro x
    dsimp [φ]
    split <;> simp [abs_of_nonneg infDist_nonneg]
  have hzero : ∀ x, φ x = 0 ↔ x ∈ frontier A := by
    intro x
    rw [hz, ← ha, abs_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ha x⟩
    by_cases hb : x ∈ frontier A
    · rw [(hzero x).mpr hb, (hf x hx).2.mpr hb]
    have hp := (isClosed_frontier.notMem_iff_infDist_pos hne).mp hb
    by_cases hi : x ∈ interior A
    · have h : 0 < φ x := by simpa [φ, interior_subset hi] using hp
      rw [Real.sign_of_pos h, Real.sign_of_pos ((hf x hx).1.mpr hi)]
    have ho : x ∉ closure A := fun hc => hb ⟨hc, hi⟩
    have hout : x ∉ A := fun h => ho (subset_closure h)
    have h : φ x < 0 := by simpa [φ, hout] using hp
    have hn : f x < 0 := lt_of_le_of_ne (not_lt.mp (mt (hf x hx).1.mp hi))
      (mt (hf x hx).2.mp hb)
    rw [Real.sign_of_neg h, Real.sign_of_neg hn]
  · ext x
    exact and_congr_right fun _ => hzero x
  · filter_upwards [(lipschitz_infDist_pt (frontier A)).ae_differentiableAt
      (μ := volume)] with x hd
    intro _ hb
    have hφ : DifferentiableAt ℝ φ x := by
      by_cases hi : x ∈ interior A
      · apply hd.congr_of_eventuallyEq
        filter_upwards [isOpen_interior.mem_nhds hi] with y hy
        simp [φ, interior_subset hy]
      · have ho : x ∈ (closure A)ᶜ := fun hc => hb ⟨hc, hi⟩
        apply hd.neg.congr_of_eventuallyEq
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with y hy
        have hout : y ∉ A := fun h => hy (subset_closure h)
        simp [φ, hout]
    have hu := unitGrad isClosed_frontier hne ha hb hφ
    refine ⟨hφ, hu, by rw [hu, sub_self, mul_zero], normalError hu, ?_⟩
    intro ε hε
    let c := ε / 3
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c, hc, ?_, -(c • gradient φ x), ?_, ?_⟩
    · intro y
      rcases lt_trichotomy (φ y) 0 with hn|hz'|hp
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hn), Real.sign_of_neg hn]
      · rw [hz', mul_zero]
      · rw [Real.sign_of_pos (mul_pos hc hp), Real.sign_of_pos hp]
    · have hg : gradient (fun y => c * φ y) x = c • gradient φ x := by
        rw [gradient, (hφ.hasFDerivAt.const_mul c).fderiv, map_smul, gradient]
      rw [hg]
      apply lt_of_le_of_lt (norm_sub_le _ _)
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hu]
      unfold c
      linarith
    · rw [normalize_neg, normalize_smul_of_pos hc, normalize_eq_self_of_norm_eq_one hu]
