import OMAStatements.S_mo_345594_c2
open OMA.S_mo_345594_c2 MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

private theorem inversion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : ℝ → E →L[ℝ] E) (h : IsC0 S) (v : E)
    (bound : ∃ M a : ℝ, a < 0 ∧ ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ M * Real.exp (a * t)) :
    InvertsAt S v := by
  obtain ⟨M, a, ha, hb⟩ := bound
  let f := fun t => S t v
  have hc : ContinuousOn f (Ici 0) := h.2.2 v
  have hi : IntegrableOn f (Ioi 0) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi ha 0).integrable.const_mul M)
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t (le_of_lt ht)
  refine ⟨hi, ?_⟩
  -- Translate finite integrals before passing to the improper integral.
  have shift (s : ℝ) (hs : 0 ≤ s) :
      S s (potential S v) = potential S v - ∫ t in (0 : ℝ)..s, f t := by
    change S s (∫ t in Ioi (0 : ℝ), f t) = (∫ t in Ioi (0 : ℝ), f t) - _
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hs, sub_sub_cancel]
    apply tendsto_nhds_unique ((S s).continuous.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id))
    apply (intervalIntegral_tendsto_integral_Ioi s (hi.mono_set (Ioi_subset_Ioi hs))
      (tendsto_atTop_add_const_left atTop s tendsto_id)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb'
    change (∫ t in s..s+b, f t) = S s (∫ t in (0 : ℝ)..b, f t)
    have sub : uIcc 0 b ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le hb']
      exact Icc_subset_Ici_self
    rw [← (S s).intervalIntegral_comp_comm (hc.mono sub).intervalIntegrable]
    have tr := intervalIntegral.integral_comp_add_left (a := 0) (b := b) f s
    rw [add_zero] at tr
    rw [← tr]
    exact intervalIntegral.integral_congr fun t ht => h.2.1 s t hs (sub ht) v
  have hd : HasDerivWithinAt (fun s => ∫ t in (0 : ℝ)..s, f t) (f 0) (Ici 0) 0 :=
    intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
      (IntervalIntegrable.refl) ⟨Ioi 0, self_mem_nhdsWithin, hi.1⟩
      ((hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
  rw [show f 0 = v from h.1 v] at hd
  exact (hd.const_sub (potential S v)).congr shift (shift 0 le_rfl)

noncomputable section

private def weight (t : ℝ) (n : ℕ) := Real.exp (-(n : ℝ) * max t 0)

private lemma contract (t : ℝ) (n : ℕ) (x : ℝ) : ‖weight t n * x‖ ≤ ‖x‖ := by
  rw [norm_mul, weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (le_max_right _ _)))

private def damp (t : ℝ) (x : SeqSpace) : SeqSpace :=
  ⟨⟨fun n => weight t n * x n, continuous_of_discreteTopology⟩,
    squeeze_zero_norm (fun n => contract t n (x n)) (by simpa using (zero_at_infty x).norm)⟩

private lemma coordBound (x : SeqSpace) (n : ℕ) : ‖x n‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm n

private def diagonal (t : ℝ) : SeqSpace →L[ℝ] SeqSpace :=
  LinearMap.mkContinuous
    ({ toFun := damp t
       map_add' := by
         intro x y
         ext n
         exact mul_add (weight t n) (x n) (y n)
       map_smul' := by
         intro c x
         ext n
         exact mul_left_comm (weight t n) c (x n) } : SeqSpace →ₗ[ℝ] SeqSpace)
    1 (by
      intro x
      rw [one_mul]
      change ‖(damp t x).toBCF‖ ≤ ‖x‖
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
        fun n => (contract t n (x n)).trans (coordBound x n))

private lemma formula (t : ℝ) (ht : 0 ≤ t) (x : SeqSpace) (n : ℕ) :
    diagonal t x n = Real.exp (-(n : ℝ) * t) * x n := by
  change weight t n * x n = _
  rw [weight, max_eq_left ht]

private lemma semigroup : IsC0 diagonal := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext n
    simp [formula 0 le_rfl]
  · intro s t hs ht x
    ext n
    rw [formula _ (add_nonneg hs ht), formula _ hs, formula _ ht, mul_add,
      Real.exp_add, mul_assoc]
  · intro x t _
    apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨K, hK, small⟩ := mem_cocompact.mp
      ((zero_at_infty x) (Metric.ball_mem_nhds 0 (half_pos hε)))
    have head : ∀ᶠ s in 𝓝[Ici 0] t, ∀ n ∈ K, dist (diagonal t x n) (diagonal s x n) < ε := by
      apply (eventually_all_finite hK.finite_of_discrete).mpr
      intro n _
      have cont : Continuous (fun s => weight s n * x n) := by unfold weight; fun_prop
      filter_upwards [Metric.tendsto_nhds.mp
        (cont.continuousWithinAt (x := t) (s := Ici 0)) ε hε] with s hs
      rw [dist_comm]
      exact hs
    filter_upwards [head] with s hs n
    by_cases hn : n ∈ K
    · exact hs n hn
    have hx : ‖x n‖ < ε / 2 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using small (show n ∈ Kᶜ from hn)
    exact (dist_le_norm_add_norm _ _).trans_lt
      ((add_le_add (contract t n (x n)) (contract s n (x n))).trans_lt (by linarith))

private def coordinate (n : ℕ) : SeqSpace →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => x n
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : SeqSpace →ₗ[ℝ] ℝ)
    1 (by intro x; rw [one_mul]; exact coordBound x n)

theorem OMA.solution : type_of% @OMA.S_mo_345594_c2.main := by
  refine ⟨fun _ _ _ _ => inversion, diagonal, semigroup, formula, ?_⟩
  intro v hv
  have inv : InvertsAt diagonal v := by
    apply inversion diagonal semigroup
    refine ⟨‖v‖, -1, by norm_num, ?_⟩
    intro t ht
    change ‖(diagonal t v).toBCF‖ ≤ _
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro n
    change ‖diagonal t v n‖ ≤ _
    rw [formula t ht, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm ‖v‖]
    by_cases hn : n = 0
    · subst n
      rw [hv, norm_zero, mul_zero]
      positivity
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h1) ht))
      (coordBound v n) (norm_nonneg _) (Real.exp_pos _).le
  refine ⟨inv, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, hv]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have val : potential diagonal v n =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t) * v n := by
    change coordinate n (∫ t in Ioi (0 : ℝ), diagonal t v) = _
    rw [← (coordinate n).integral_comp_comm inv.1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => formula t (le_of_lt ht) v n
  rw [val, integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hn'), mul_zero, Real.exp_zero]
  field_simp
end
