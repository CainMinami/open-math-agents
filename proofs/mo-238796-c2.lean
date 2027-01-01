import OMAStatements.S_mo_238796_c2

open Filter Topology LSeries OMA.S_mo_238796_c2
open scoped ArithmeticFunction.Moebius

private theorem approximate {f : ℂ → ℂ} (h : Expands f) : Approximable f := by
  obtain ⟨σ, a, ha⟩ := h
  let k := σ + 1
  have hk : σ < k := by unfold k; linarith
  have ht := ha k (by simpa using hk)
  have hz : Tendsto (term a k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self]
      using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  obtain ⟨C, hC⟩ := hz.norm.bddAbove_range
  have hb (n : ℕ) : ‖term a k n‖ ≤ C := hC (Set.mem_range_self n)
  refine ⟨k, C, (norm_nonneg _).trans (hb 0), ?_⟩
  let P := fun N : ℕ => fun s : {z : ℂ // k + 1 < z.re} =>
    ∑ n ∈ Finset.range N, term a s.val n
  have hp : Tendsto P atTop (𝓝 (fun s => f s.val)) :=
    tendsto_pi_nhds.mpr fun s => ha s.val (by linarith [s.property])
  refine mem_closure_of_tendsto hp (Eventually.of_forall fun N => ⟨N, a, ?_, rfl⟩)
  intro n _ hn
  have he := hb n
  rw [norm_term_eq, if_neg hn, Complex.ofReal_re] at he
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)).mp he

private theorem expand {f : ℂ → ℂ} (h : Approximable f) : Expands f := by
  obtain ⟨k, C, hC, hf⟩ := h
  let R := fun n : ℕ => C * (n : ℝ) ^ k
  have hR (n : ℕ) : 0 ≤ R n := by unfold R; positivity
  let K : Set (ℕ → ℂ) := Set.univ.pi (fun n => Metric.closedBall 0 (R n))
  have hc : IsCompact K := isCompact_univ_pi fun n => isCompact_closedBall _ _
  have bound {a : ℕ → ℂ} (ha : a ∈ K) (n : ℕ) : ‖a n‖ ≤ R n := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha n (Set.mem_univ n)
  let D := {z : ℂ // k + 1 < z.re}
  let F := fun a : ℕ → ℂ => fun s : D => LSeries a s.val
  -- A single absolutely summable majorant for each evaluation on the box K.
  have cont : ContinuousOn F K := by
    apply continuousOn_pi.mpr
    intro s
    let g := fun n : ℕ => (R n : ℂ)
    have hg (n : ℕ) : ‖g n‖ = R n := by
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hR n)]
    have hs : LSeriesSummable g s.val := by
      apply LSeriesSummable_of_le_const_mul_rpow s.property
      exact ⟨C, fun n _ => by rw [hg, add_sub_cancel_right]⟩
    refine continuousOn_tsum (f := fun n a => term a s.val n) ?_ hs.norm ?_
    · intro n
      by_cases hn : n = 0
      · subst n
        simp only [term_zero]
        exact continuousOn_const
      · simp only [term_of_ne_zero hn]
        exact ((continuous_apply n).div_const _).continuousOn
    · intro n a ha
      exact norm_term_le s.val ((bound ha n).trans_eq (hg n).symm)
  -- The compact image contains every allowed finite polynomial, hence its closure.
  have him : (fun s : D => f s.val) ∈ F '' K := by
    refine closure_minimal ?_ (hc.image_of_continuousOn cont).isClosed hf
    rintro p ⟨N, b, hb, rfl⟩
    let a := fun n : ℕ => if n ∈ Finset.range N ∧ n ≠ 0 then b n else 0
    refine ⟨a, ?_, ?_⟩
    · intro n _
      rw [Metric.mem_closedBall, dist_zero_right]
      unfold a
      split
      · next h => exact hb n h.1 h.2
      · simpa using hR n
    · funext s
      change (∑' n, term a s.val n) = _
      rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp [term, a, -Finset.mem_range, hn])]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h0 : n = 0
      · simp [h0]
      · simp [term, a, -Finset.mem_range, hn, h0]
  obtain ⟨a, ha, he⟩ := him
  refine ⟨k + 1, a, fun s hs => ?_⟩
  have hsum : LSeriesSummable a s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    exact ⟨C, fun n _ => by rw [add_sub_cancel_right]; exact bound ha n⟩
  have heq : LSeries a s = f s := congrFun he ⟨s, hs⟩
  rw [← heq]
  exact HasSum.tendsto_sum_nat hsum.LSeriesHasSum

theorem OMA.solution : type_of% @OMA.S_mo_238796_c2.main := by
  refine ⟨fun _ => ⟨approximate, expand⟩, fun s hs => ⟨LSeriesHasSum_one hs, ?_⟩⟩
  refine LSeriesHasSum_iff.mpr ⟨ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs, ?_⟩
  rw [← LSeries_one_eq_riemannZeta hs]
  exact (inv_eq_of_mul_eq_one_right (LSeries_one_mul_Lseries_moebius hs)).symm
