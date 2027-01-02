import OMAStatements.S_arxiv_2104_09401_c2
import Mathlib

/-!
Proof of arxiv-2104.09401-c2. Source of the argument for the first three parts: M. Wechsung and F. Konietschke,
Section 6.2, https://arxiv.org/abs/2104.09401 (positivity of the covariance kernel outside the relevant window, and
the 2 x 2 determinant criterion). The model in the fourth part is our own: the non-diseased scores of the two markers
are the same Exp(1) variable, the diseased scores are Y and Y / 2 with Y of law Exp(1), and p = 3/4, q = 1/4. By Fubini
each covariance form is a variance of an explicit function of one uniform variable; the two variances are 1/180 for
the total area and larger for the partial area.
-/

namespace OMA.P2104c2

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2104_09401_c2

lemma and_meas {X : Type*} [MeasurableSpace X] {p q : X → Prop} (h1 : MeasurableSet {x | p x})
    (h2 : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := by
  rw [Set.ofPred_and]; exact h1.inter h2

section general

variable {k : ℕ} (P : Measure (Fin k → ℝ)) [IsProbabilityMeasure P]

instance margProb (i : Fin k) : IsProbabilityMeasure (marginal P i) :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable

lemma cdf_marg (i : Fin k) (u : ℝ) : cdf (marginal P i) u = P.real {x | x i ≤ u} := by
  rw [cdf_eq_real, marginal, map_measureReal_apply (measurable_pi_apply i) measurableSet_Iic]
  rfl

lemma meas_joint (i j : Fin k) :
    Measurable (fun z : ℝ × ℝ => P.real {x | x i ≤ z.1 ∧ x j ≤ z.2}) := by
  have hs : MeasurableSet {w : (ℝ × ℝ) × (Fin k → ℝ) | w.2 i ≤ w.1.1 ∧ w.2 j ≤ w.1.2} :=
    and_meas (measurableSet_le (by fun_prop) (by fun_prop))
      (measurableSet_le (by fun_prop) (by fun_prop))
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

lemma meas_bridge (i j : Fin k) : Measurable (fun z : ℝ × ℝ => bridgeCov P i j z.1 z.2) :=
  (meas_joint P i j).sub (((monotone_cdf _).measurable.comp measurable_fst).mul
    ((monotone_cdf _).measurable.comp measurable_snd))

lemma bridge_bdd (i j : Fin k) (u v : ℝ) : |bridgeCov P i j u v| ≤ 1 := by
  have h1 : 0 ≤ P.real {x | x i ≤ u ∧ x j ≤ v} := measureReal_nonneg
  have h2 : P.real {x | x i ≤ u ∧ x j ≤ v} ≤ 1 := measureReal_le_one
  have h3 := cdf_nonneg (marginal P i) u
  have h4 := cdf_le_one (marginal P i) u
  have h5 := cdf_nonneg (marginal P j) v
  have h6 := cdf_le_one (marginal P j) v
  have h7 := mul_nonneg h3 h5
  have h8 := mul_le_one₀ h4 h5 h6
  unfold bridgeCov
  rw [abs_le]
  constructor <;> linarith

lemma integrable_bridge (i j : Fin k) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun z : ℝ × ℝ => bridgeCov P i j z.1 z.2) μ :=
  Integrable.of_bound (meas_bridge P i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact bridge_bdd P i j z.1 z.2)

lemma bridge_diag (i : Fin k) (u v : ℝ) :
    bridgeCov P i i u v =
      cdf (marginal P i) (min u v) * (1 - cdf (marginal P i) (max u v)) := by
  have h : P.real {x | x i ≤ u ∧ x i ≤ v} = cdf (marginal P i) (min u v) := by
    rw [cdf_marg]
    congr 1
    ext x
    simp [le_min_iff]
  unfold bridgeCov
  rw [h]
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv, max_eq_right huv]; ring
  · rw [min_eq_right huv, max_eq_left huv]; ring

lemma bridge_nonneg (i : Fin k) (u v : ℝ) : 0 ≤ bridgeCov P i i u v := by
  rw [bridge_diag]
  exact mul_nonneg (cdf_nonneg _ _) (by linarith [cdf_le_one (marginal P i) (max u v)])

lemma bridge_symm (i j : Fin k) (u v : ℝ) : bridgeCov P i j u v = bridgeCov P j i v u := by
  unfold bridgeCov
  rw [mul_comm]
  congr 2
  ext x
  exact and_comm

lemma diag_le (i : Fin k) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (S : Set (ℝ × ℝ)) :
    ∫ z in S, bridgeCov P i i z.1 z.2 ∂μ ≤
      ∫ z in (univ : Set ℝ) ×ˢ (univ : Set ℝ), bridgeCov P i i z.1 z.2 ∂μ := by
  apply setIntegral_mono_set (integrable_bridge P i i _)
  · exact Filter.Eventually.of_forall fun z => bridge_nonneg P i z.1 z.2
  · exact LE.le.eventuallyLE (by rw [univ_prod_univ]; exact subset_univ _)

lemma diag_lt (i : Fin k) (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Set (ℝ × ℝ)) (b : ℝ)
    (hS : Disjoint S (Ioi b ×ˢ Ioi b)) (hpos : 0 < cdf (marginal P i) b)
    (hlt : ∀ x, cdf (marginal P i) x < 1) (hν : cdf ν b < 1) :
    ∫ z in S, bridgeCov P i i z.1 z.2 ∂(ν.prod ν) <
      ∫ z in (univ : Set ℝ) ×ˢ (univ : Set ℝ), bridgeCov P i i z.1 z.2 ∂(ν.prod ν) := by
  have hT : MeasurableSet (Ioi b ×ˢ Ioi b : Set (ℝ × ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hνb : 0 < ν (Ioi b) := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [← compl_Iic, prob_compl_eq_zero_iff measurableSet_Iic] at h0
    rw [cdf_eq_real, measureReal_def, h0] at hν
    simp at hν
  have hpos' : ∀ z ∈ (Ioi b ×ˢ Ioi b : Set (ℝ × ℝ)), 0 < bridgeCov P i i z.1 z.2 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [bridge_diag]
    refine mul_pos (lt_of_lt_of_le hpos (monotone_cdf _ ?_)) (by linarith [hlt (max u v)])
    exact le_min (le_of_lt hu) (le_of_lt hv)
  have hTpos : 0 < ∫ z in (Ioi b ×ˢ Ioi b : Set (ℝ × ℝ)), bridgeCov P i i z.1 z.2 ∂(ν.prod ν) := by
    have hnn : (0 : ℝ × ℝ → ℝ) ≤ᵐ[(ν.prod ν).restrict (Ioi b ×ˢ Ioi b)]
        (fun z : ℝ × ℝ => bridgeCov P i i z.1 z.2) := by
      refine Filter.Eventually.of_forall fun z => ?_
      show (0 : ℝ) ≤ bridgeCov P i i z.1 z.2
      exact bridge_nonneg P i z.1 z.2
    have hio : IntegrableOn (fun z : ℝ × ℝ => bridgeCov P i i z.1 z.2) (Ioi b ×ˢ Ioi b)
        (ν.prod ν) := (integrable_bridge P i i (ν.prod ν)).integrableOn
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hio]
    have : (Function.support (fun z : ℝ × ℝ => bridgeCov P i i z.1 z.2) ∩ Ioi b ×ˢ Ioi b)
        = Ioi b ×ˢ Ioi b := by
      apply inter_eq_right.2
      intro z hz
      exact (hpos' z hz).ne'
    rw [this, Measure.prod_prod]
    exact ENNReal.mul_pos hνb.ne' hνb.ne'
  have hU := setIntegral_union (μ := ν.prod ν) (f := fun z : ℝ × ℝ => bridgeCov P i i z.1 z.2) hS hT
    (integrable_bridge P i i (ν.prod ν)).integrableOn
    (integrable_bridge P i i (ν.prod ν)).integrableOn
  have := diag_le P i (ν.prod ν) (S ∪ Ioi b ×ˢ Ioi b)
  rw [hU] at this
  linarith

end general

section parts

variable {k : ℕ} (P0 P1 : Measure (Fin k → ℝ)) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]

lemma cdf_pos_of_deriv (μ : Measure ℝ) (b : ℝ) (h : 0 < deriv (fun t => cdf μ t) b) :
    0 < cdf μ b := by
  rcases (cdf_nonneg μ b).lt_or_eq with h0 | h0
  · exact h0
  · exfalso
    have hm : IsLocalMin (fun t => cdf μ t) b :=
      Filter.Eventually.of_forall fun x => by
        show cdf μ b ≤ cdf μ x
        rw [← h0]; exact cdf_nonneg μ x
    rw [hm.deriv_eq_zero] at h
    exact lt_irrefl _ h

lemma part1 (p q l : ℝ) (h : Admissible P0 P1 p q) (hl : l ∈ Ioo (0 : ℝ) 1) (i : Fin k) :
    partialCov P0 P1 p q l i i < totalCov P0 P1 l i i := by
  have hl0 : 0 < l⁻¹ := inv_pos.2 hl.1
  have hl1 : 0 < (1 - l)⁻¹ := inv_pos.2 (by linarith [hl.2])
  have hb := h.smooth i (upperCut P1 q i) (by simp)
  have hdis : Disjoint (Ioc (lowerCut P0 p i) (upperCut P1 q i) ×ˢ
      Ioc (lowerCut P0 p i) (upperCut P1 q i))
      (Ioi (upperCut P1 q i) ×ˢ Ioi (upperCut P1 q i)) := by
    rw [Set.disjoint_left]
    rintro z hz hz'
    exact absurd hz.1.2 (not_le.2 hz'.1)
  have h1 := diag_lt P0 i (marginal P1 i) _ _ hdis (cdf_pos_of_deriv _ _ hb.2.1)
    (fun x => (h.lt_one i x).1) ((h.lt_one i _).2)
  have h2 := diag_le P1 i ((marginal P0 i).prod (marginal P0 i))
    (Ioc (lowerCut P0 p i) (upperCut P1 q i) ×ˢ Ioc (lowerCut P0 p i) (upperCut P1 q i))
  simp only [partialCov, totalCov, asympCov, Matrix.of_apply]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hl0) (mul_le_mul_of_nonneg_left h2 hl1.le)

lemma asymp_symm (l : ℝ) (I : Fin k → Set ℝ) (i j : Fin k) :
    asympCov P0 P1 l I i j = asympCov P0 P1 l I j i := by
  simp only [asympCov, Matrix.of_apply]
  congr 2
  · rw [← setIntegral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    congr 1
    funext z
    exact bridge_symm P0 i j _ _
  · rw [← setIntegral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    congr 1
    funext z
    exact bridge_symm P1 i j _ _

lemma bridge_indep (P : Measure (Fin k → ℝ)) [IsProbabilityMeasure P] (i j : Fin k)
    (h : IndepFun (fun x : Fin k → ℝ => x i) (fun x => x j) P) (u v : ℝ) :
    bridgeCov P i j u v = 0 := by
  have := h.measure_inter_preimage_eq_mul (Iic u) (Iic v) measurableSet_Iic measurableSet_Iic
  have h2 : P.real {x | x i ≤ u ∧ x j ≤ v} = P.real {x | x i ≤ u} * P.real {x | x j ≤ v} := by
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    congr 1
  rw [bridgeCov, h2, cdf_marg, cdf_marg, sub_self]

lemma part3 (p q l : ℝ) (h : Admissible P0 P1 p q) (hl : l ∈ Ioo (0 : ℝ) 1)
    (hi : ∀ i j, i ≠ j → IndepFun (fun x : Fin k → ℝ => x i) (fun x => x j) P0 ∧
        IndepFun (fun x : Fin k → ℝ => x i) (fun x => x j) P1) (c : Fin k → ℝ) (hc : c ≠ 0) :
    contrastVar (partialCov P0 P1 p q l) c < contrastVar (totalCov P0 P1 l) c := by
  have hoff : ∀ (I : Fin k → Set ℝ) (i j : Fin k), i ≠ j → asympCov P0 P1 l I i j = 0 := by
    intro I i j hij
    simp only [asympCov, Matrix.of_apply, bridge_indep P0 i j (hi i j hij).1,
      bridge_indep P1 i j (hi i j hij).2]
    simp
  have hred : ∀ I : Fin k → Set ℝ, contrastVar (asympCov P0 P1 l I) c =
      ∑ i, c i * asympCov P0 P1 l I i i * c i := by
    intro I
    unfold contrastVar
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      rw [hoff I i j (Ne.symm hj)]; ring
    · simp
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hc
  have hd := part1 P0 P1 p q l h hl
  unfold partialCov totalCov at *
  rw [hred, hred]
  apply Finset.sum_lt_sum
  · intro i _
    nlinarith [hd i, mul_nonneg (mul_self_nonneg (c i)) (sub_nonneg.2 (hd i).le)]
  · refine ⟨m, Finset.mem_univ _, ?_⟩
    have : 0 < c m * c m := mul_self_pos.2 hm
    nlinarith [mul_pos this (sub_pos.2 (hd m))]

end parts

lemma part2 (P0 P1 : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (p q l : ℝ) (h : Admissible P0 P1 p q) (hl : l ∈ Ioo (0 : ℝ) 1) :
    (∀ c : Fin 2 → ℝ, c ≠ 0 →
            contrastVar (partialCov P0 P1 p q l) c < contrastVar (totalCov P0 P1 l) c) ↔
          (totalCov P0 P1 l - partialCov P0 P1 p q l) 0 1 ^ 2 <
            (totalCov P0 P1 l - partialCov P0 P1 p q l) 0 0 *
              (totalCov P0 P1 l - partialCov P0 P1 p q l) 1 1 := by
  have hA := part1 P0 P1 p q l h hl 0
  have hs1 : partialCov P0 P1 p q l 1 0 = partialCov P0 P1 p q l 0 1 := asymp_symm _ _ _ _ _ _
  have hs2 : totalCov P0 P1 l 1 0 = totalCov P0 P1 l 0 1 := asymp_symm _ _ _ _ _ _
  simp only [Matrix.sub_apply, contrastVar, Fin.sum_univ_two, hs1, hs2]
  generalize partialCov P0 P1 p q l 0 0 = a0 at *
  generalize partialCov P0 P1 p q l 0 1 = b0 at *
  generalize partialCov P0 P1 p q l 1 1 = d0 at *
  generalize totalCov P0 P1 l 0 0 = a1 at *
  generalize totalCov P0 P1 l 0 1 = b1 at *
  generalize totalCov P0 P1 l 1 1 = d1 at *
  have hA' : 0 < a1 - a0 := sub_pos.2 hA
  constructor
  · intro H
    have hne : (![b1 - b0, -(a1 - a0)] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
      linarith
    have h1 := H _ hne
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : 0 < (a1 - a0) * ((a1 - a0) * (d1 - d0) - (b1 - b0) ^ 2) := by nlinarith
    have h3 := (mul_pos_iff_of_pos_left hA').1 h2
    linarith
  · intro H c hc
    have hkey : 0 < (a1 - a0) * (c 0 * (a1 - a0) * c 0 + 2 * (c 0 * (b1 - b0) * c 1)
        + c 1 * (d1 - d0) * c 1) := by
      have e : (a1 - a0) * (c 0 * (a1 - a0) * c 0 + 2 * (c 0 * (b1 - b0) * c 1)
        + c 1 * (d1 - d0) * c 1) = ((a1 - a0) * c 0 + (b1 - b0) * c 1) ^ 2 +
          ((a1 - a0) * (d1 - d0) - (b1 - b0) ^ 2) * c 1 ^ 2 := by ring
      rw [e]
      by_cases h1 : c 1 = 0
      · have h0 : c 0 ≠ 0 := by
          intro h0
          apply hc
          funext i
          fin_cases i
          · exact h0
          · exact h1
        rw [h1]
        have : 0 < ((a1 - a0) * c 0) ^ 2 := by positivity
        simpa using this
      · have : 0 < ((a1 - a0) * (d1 - d0) - (b1 - b0) ^ 2) * c 1 ^ 2 :=
          mul_pos (by linarith) (by positivity)
        nlinarith [sq_nonneg ((a1 - a0) * c 0 + (b1 - b0) * c 1)]
    have h3 := (mul_pos_iff_of_pos_left hA').1 hkey
    linarith

lemma swap {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] (ν : Measure Z) (P : Measure X)
    [IsFiniteMeasure ν] [IsFiniteMeasure P] {A : Set (Z × X)} (hA : MeasurableSet A) :
    ∫ z, P.real (Prod.mk z ⁻¹' A) ∂ν = ∫ x, ν.real ((fun z => (z, x)) ⁻¹' A) ∂P := by
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
    integral_toReal (measurable_measure_prodMk_right hA).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
    ← Measure.prod_apply hA, ← Measure.prod_apply_symm hA]

section example_model

/-- The uniform law on the unit interval. -/
noncomputable def U : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

/-- The exponential variable of rate `t` driven by a uniform variable. -/
noncomputable def hh (t s : ℝ) : ℝ := -Real.log s / t

lemma meas_hh (t : ℝ) : Measurable (hh t) := (Real.measurable_log.neg).div_const t

/-- Two exponential markers driven by the same uniform variable. -/
noncomputable def ex (t : Fin 2 → ℝ) : Measure (Fin 2 → ℝ) := U.map (fun s i => hh (t i) s)

lemma meas_vec (t : Fin 2 → ℝ) : Measurable (fun (s : ℝ) (i : Fin 2) => hh (t i) s) :=
  measurable_pi_lambda _ fun i => meas_hh (t i)

instance (t : Fin 2 → ℝ) : IsProbabilityMeasure (ex t) :=
  Measure.isProbabilityMeasure_map (meas_vec t).aemeasurable

instance (t : ℝ) : IsProbabilityMeasure (U.map (hh t)) :=
  Measure.isProbabilityMeasure_map (meas_hh t).aemeasurable

lemma marg_ex (t : Fin 2 → ℝ) (i : Fin 2) : marginal (ex t) i = U.map (hh (t i)) := by
  rw [marginal, ex, Measure.map_map (measurable_pi_apply i) (meas_vec t)]
  rfl

lemma bridge_ex (t : Fin 2 → ℝ) (i j : Fin 2) (u v : ℝ) :
    bridgeCov (ex t) i j u v = U.real {s | hh (t i) s ≤ u ∧ hh (t j) s ≤ v} -
      U.real {s | hh (t i) s ≤ u} * U.real {s | hh (t j) s ≤ v} := by
  have h1 : ∀ i u, MeasurableSet {x : Fin 2 → ℝ | x i ≤ u} := fun i u =>
    measurableSet_le (measurable_pi_apply i) measurable_const
  rw [bridgeCov, cdf_marg, cdf_marg, ex, map_measureReal_apply (meas_vec t) (h1 i u),
    map_measureReal_apply (meas_vec t) (h1 j v),
    map_measureReal_apply (meas_vec t) (and_meas (h1 i u) (h1 j v))]
  rfl

/-- The projection of the limit onto one subject. -/
noncomputable def phi (t τ : ℝ) (I : Set ℝ) (s : ℝ) : ℝ := (U.map (hh τ)).real (I ∩ Ici (hh t s))

lemma meas_phi (t τ : ℝ) (I : Set ℝ) : Measurable (phi t τ I) := by
  have h : Antitone (fun y : ℝ => (U.map (hh τ)).real (I ∩ Ici y)) := by
    intro x y hxy
    exact measureReal_mono (inter_subset_inter_right _ (Ici_subset_Ici.2 hxy))
  exact h.measurable.comp (meas_hh t)

lemma phi_bdd (t τ : ℝ) (I : Set ℝ) (s : ℝ) : ‖phi t τ I s‖ ≤ 1 := by
  have h0 : 0 ≤ phi t τ I s := measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact measureReal_le_one

lemma int_phi (t τ : ℝ) (I : Set ℝ) : Integrable (phi t τ I) U :=
  Integrable.of_bound (meas_phi t τ I).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (phi_bdd t τ I))

lemma int_phi_mul (t τ : ℝ) (I : Set ℝ) (t' τ' : ℝ) (I' : Set ℝ) :
    Integrable (fun s => phi t τ I s * phi t' τ' I' s) U :=
  (int_phi t' τ' I').bdd_mul (meas_phi t τ I).aestronglyMeasurable
    (Filter.Eventually.of_forall (phi_bdd t τ I))

lemma cov_ex (t τ : Fin 2 → ℝ) (i j : Fin 2) {I J : Set ℝ} (hI : MeasurableSet I)
    (hJ : MeasurableSet J) :
    ∫ z in I ×ˢ J, bridgeCov (ex t) i j z.1 z.2 ∂((marginal (ex τ) i).prod (marginal (ex τ) j)) =
      (∫ s, phi (t i) (τ i) I s * phi (t j) (τ j) J s ∂U) -
        (∫ s, phi (t i) (τ i) I s ∂U) * (∫ s, phi (t j) (τ j) J s ∂U) := by
  rw [marg_ex, marg_ex]
  set νi := U.map (hh (τ i)) with hνi
  set νj := U.map (hh (τ j)) with hνj
  have hA : MeasurableSet {w : (ℝ × ℝ) × ℝ | hh (t i) w.2 ≤ w.1.1 ∧ hh (t j) w.2 ≤ w.1.2} :=
    (measurableSet_le ((meas_hh _).comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
    (measurableSet_le ((meas_hh _).comp measurable_snd)
      (measurable_snd.comp measurable_fst))
  have hB : ∀ a : ℝ, MeasurableSet {w : ℝ × ℝ | hh a w.2 ≤ w.1} := fun a =>
    measurableSet_le ((meas_hh _).comp measurable_snd) measurable_fst
  have e1 : ∫ z in I ×ˢ J, U.real {s | hh (t i) s ≤ z.1 ∧ hh (t j) s ≤ z.2} ∂(νi.prod νj) =
      ∫ s, phi (t i) (τ i) I s * phi (t j) (τ j) J s ∂U := by
    have := swap ((νi.prod νj).restrict (I ×ˢ J)) U hA
    refine this.trans ?_
    congr 1
    funext s
    rw [measureReal_restrict_apply (hA.preimage (by fun_prop))]
    have hset : (fun z : ℝ × ℝ => (z, s)) ⁻¹'
        {w : (ℝ × ℝ) × ℝ | hh (t i) w.2 ≤ w.1.1 ∧ hh (t j) w.2 ≤ w.1.2} ∩ I ×ˢ J =
        (I ∩ Ici (hh (t i) s)) ×ˢ (J ∩ Ici (hh (t j) s)) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ici]
      tauto
    rw [hset, measureReal_prod_prod]
    rfl
  have e2 : ∀ (a b : ℝ) {K : Set ℝ}, MeasurableSet K →
      ∫ u in K, U.real {s | hh a s ≤ u} ∂(U.map (hh b)) = ∫ s, phi a b K s ∂U := by
    intro a b K hK
    have := swap ((U.map (hh b)).restrict K) U (hB a)
    refine this.trans ?_
    congr 1
    funext s
    rw [measureReal_restrict_apply ((hB a).preimage (by fun_prop)), inter_comm]
    rfl
  have hint1 : Integrable (fun z : ℝ × ℝ => U.real {s | hh (t i) s ≤ z.1 ∧ hh (t j) s ≤ z.2})
      ((νi.prod νj).restrict (I ×ˢ J)) :=
    Integrable.of_bound (measurable_measure_prodMk_left hA).ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint2 : Integrable (fun z : ℝ × ℝ =>
      U.real {s | hh (t i) s ≤ z.1} * U.real {s | hh (t j) s ≤ z.2})
      ((νi.prod νj).restrict (I ×ˢ J)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (Filter.Eventually.of_forall fun z => ?_)
    · exact ((measurable_measure_prodMk_left (hB (t i))).ennreal_toReal.comp measurable_fst).mul
        ((measurable_measure_prodMk_left (hB (t j))).ennreal_toReal.comp measurable_snd)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      exact mul_le_one₀ measureReal_le_one measureReal_nonneg measureReal_le_one
  simp only [bridge_ex]
  rw [integral_sub hint1 hint2, e1,
    setIntegral_prod_mul (fun u => U.real {s | hh (t i) s ≤ u}) (fun v => U.real {s | hh (t j) s ≤ v}),
    hνi, hνj, e2 _ _ hI, e2 _ _ hJ]

/-- The variance under the uniform law. -/
noncomputable def V (f : ℝ → ℝ) : ℝ := (∫ s, f s ^ 2 ∂U) - (∫ s, f s ∂U) ^ 2

lemma contrast_ex (t τ : Fin 2 → ℝ) (l : ℝ) (I : Fin 2 → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    contrastVar (asympCov (ex t) (ex τ) l I) ![1, -1] =
      l⁻¹ * V (fun s => phi (t 0) (τ 0) (I 0) s - phi (t 1) (τ 1) (I 1) s) +
      (1 - l)⁻¹ * V (fun s => phi (τ 0) (t 0) (I 0) s - phi (τ 1) (t 1) (I 1) s) := by
  have key : ∀ a b c d : ℝ, V (fun s => phi a b (I 0) s - phi c d (I 1) s) =
      ((∫ s, phi a b (I 0) s * phi a b (I 0) s ∂U) - (∫ s, phi a b (I 0) s ∂U) * ∫ s, phi a b (I 0) s ∂U)
      - 2 * ((∫ s, phi a b (I 0) s * phi c d (I 1) s ∂U) -
        (∫ s, phi a b (I 0) s ∂U) * ∫ s, phi c d (I 1) s ∂U)
      + ((∫ s, phi c d (I 1) s * phi c d (I 1) s ∂U) -
        (∫ s, phi c d (I 1) s ∂U) * ∫ s, phi c d (I 1) s ∂U) := by
    intro a b c d
    have e : ∫ s, (phi a b (I 0) s - phi c d (I 1) s) ^ 2 ∂U =
        (∫ s, phi a b (I 0) s * phi a b (I 0) s ∂U) - 2 * (∫ s, phi a b (I 0) s * phi c d (I 1) s ∂U)
        + ∫ s, phi c d (I 1) s * phi c d (I 1) s ∂U := by
      have i1 := int_phi_mul a b (I 0) a b (I 0)
      have i2 := (int_phi_mul a b (I 0) c d (I 1)).const_mul 2
      have i3 := int_phi_mul c d (I 1) c d (I 1)
      have i4 : Integrable (fun s => phi a b (I 0) s * phi a b (I 0) s -
        2 * (phi a b (I 0) s * phi c d (I 1) s)) U := i1.sub i2
      rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_add i4 i3]
      congr 1
      funext s
      ring
    rw [V, e, integral_sub (int_phi _ _ _) (int_phi _ _ _)]
    ring
  have hs := asymp_symm (ex t) (ex τ) l I 1 0
  simp only [contrastVar, Fin.sum_univ_two, hs]
  rw [key, key]
  simp only [asympCov, Matrix.of_apply, cov_ex _ _ _ _ (hI _) (hI _)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma hh_le {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    hh t r ≤ x ↔ Real.exp (-(t * x)) ≤ r := by
  rw [hh, div_le_iff₀ ht, ← Real.le_log_iff_exp_le hr]
  constructor <;> intro h <;> linarith

lemma le_hh {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    x ≤ hh t r ↔ r ≤ Real.exp (-(t * x)) := by
  rw [hh, le_div_iff₀ ht, ← Real.log_le_iff_le_exp hr]
  constructor <;> intro h <;> linarith

lemma lt_hh {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    x < hh t r ↔ r < Real.exp (-(t * x)) := by
  rw [← not_le, hh_le ht hr, not_le]

lemma map_real (τ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (U.map (hh τ)).real S = volume.real (hh τ ⁻¹' S ∩ Ioc 0 1) := by
  rw [map_measureReal_apply (meas_hh τ) hS, U, measureReal_restrict_apply (meas_hh τ hS)]

lemma vol_sandwich {S : Set ℝ} {a b : ℝ} (h1 : Ioo a b ⊆ S) (h2 : S ⊆ Icc a b) :
    volume.real S = max 0 (b - a) := by
  have hf : volume S ≠ ⊤ := ((measure_mono h2).trans_lt (by simp)).ne
  apply le_antisymm
  · refine (measureReal_mono h2 (by simp)).trans ?_
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]
  · refine le_trans ?_ (measureReal_mono h1 hf)
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]

lemma phi_univ {t τ : ℝ} (hτ : 0 < τ) (ht : 0 < t) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    phi t τ univ s = Real.exp (-(τ * hh t s)) := by
  have h0 : 0 ≤ hh t s := by
    rw [le_hh ht hs.1]; simpa using hs.2
  have h1 : Real.exp (-(τ * hh t s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hτ.le h0
    linarith
  rw [phi, map_real τ (MeasurableSet.univ.inter measurableSet_Ici),
    vol_sandwich (a := 0) (b := Real.exp (-(τ * hh t s)))]
  · rw [sub_zero, max_eq_right (Real.exp_pos _).le]
  · intro r hr
    exact ⟨⟨mem_univ _, (le_hh hτ hr.1 _).2 hr.2.le⟩, hr.1, hr.2.le.trans h1⟩
  · intro r hr
    exact ⟨hr.2.1.le, (le_hh hτ hr.2.1 _).1 hr.1.2⟩

lemma phi_Ioc {t τ A B : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) {s : ℝ} :
    phi t τ (Ioc A B) s = max 0 (min (Real.exp (-(τ * A))) (Real.exp (-(τ * hh t s)))
      - Real.exp (-(τ * B))) := by
  have h1 : Real.exp (-(τ * A)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hτ.le hA
    linarith
  rw [phi, map_real τ (measurableSet_Ioc.inter measurableSet_Ici)]
  apply vol_sandwich
  · intro r hr
    have hr0 : 0 < r := (Real.exp_pos _).trans hr.1
    have h2 := lt_min_iff.1 hr.2
    exact ⟨⟨⟨(lt_hh hτ hr0 _).2 h2.1, (hh_le hτ hr0 _).2 hr.1.le⟩, (le_hh hτ hr0 _).2 h2.2.le⟩,
      hr0, h2.1.le.trans h1⟩
  · intro r hr
    have hr0 : 0 < r := hr.2.1
    exact ⟨(hh_le hτ hr0 _).1 hr.1.1.2, le_min ((lt_hh hτ hr0 _).1 hr.1.1.1).le
      ((le_hh hτ hr0 _).1 hr.1.2)⟩

lemma cdf_hh {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cdf (U.map (hh t)) x = max 0 (1 - Real.exp (-(t * x))) := by
  rw [cdf_eq_real, map_real t measurableSet_Iic]
  apply vol_sandwich
  · intro r hr
    have hr0 : 0 < r := (Real.exp_pos _).trans hr.1
    exact ⟨(hh_le ht hr0 _).2 hr.1.le, hr0, hr.2.le⟩
  · intro r hr
    exact ⟨(hh_le ht hr.2.1 _).1 hr.1, hr.2.2⟩

lemma quantile_hh {t : ℝ} (ht : 0 < t) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    quantile (U.map (hh t)) (1 - w) = hh t w := by
  have : {x : ℝ | 1 - w ≤ cdf (U.map (hh t)) x} = Ici (hh t w) := by
    ext x
    rw [mem_ofPred_eq, cdf_hh ht, mem_Ici, hh_le ht hw.1, le_max_iff]
    constructor
    · rintro (h | h)
      · linarith [hw.2]
      · linarith
    · intro h
      right; linarith
  rw [quantile, this, csInf_Ici]

lemma smooth_hh {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (fun y => cdf (U.map (hh t)) y) x ∧
      0 < deriv (fun y => cdf (U.map (hh t)) y) x := by
  have he : (fun y => cdf (U.map (hh t)) y) =ᶠ[nhds x] fun y => 1 - Real.exp (-(t * y)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [cdf_hh ht, max_eq_right]
    have : Real.exp (-(t * y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_pos ht hy
      linarith
    linarith
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ he
    fun_prop
  · rw [he.deriv_eq]
    have hd : HasDerivAt (fun y => 1 - Real.exp (-(t * y))) (-(Real.exp (-(t * x)) * -(t * 1))) x := by
      have h1 : HasDerivAt (fun y : ℝ => -(t * y)) (-(t * 1)) x :=
        ((hasDerivAt_id x).const_mul t).neg
      simpa using h1.exp.const_sub 1
    rw [hd.deriv]
    have := mul_pos (Real.exp_pos (-(t * x))) ht
    linarith

lemma cdf_hh_lt {t : ℝ} (ht : 0 < t) (x : ℝ) : cdf (U.map (hh t)) x < 1 := by
  rw [cdf_hh ht]
  exact max_lt one_pos (by linarith [Real.exp_pos (-(t * x))])

lemma V_congr {f g : ℝ → ℝ} (h : ∀ s ∈ Ioc (0 : ℝ) 1, f s = g s) :
    V f = (∫ s in (0 : ℝ)..1, g s ^ 2) - (∫ s in (0 : ℝ)..1, g s) ^ 2 := by
  rw [V, U, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc h,
    setIntegral_congr_fun measurableSet_Ioc (fun s hs => by simp only [h s hs] : EqOn (fun s => f s ^ 2) (fun s => g s ^ 2) (Ioc 0 1))]

lemma ftc {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hFc : Continuous F) :
    ∫ s in a..b, f s = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc.continuousOn hF
    (hf.intervalIntegrable _ _)

lemma split4 {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    ∫ s in (0 : ℝ)..1, f s = (∫ s in (0 : ℝ)..a, f s) + (∫ s in a..b, f s) + (∫ s in b..c, f s)
      + ∫ s in c..1, f s := by
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]

lemma piece {f g F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hfg : ∀ x ∈ Icc a b, f x = g x)
    (hg : Continuous g) (hF : ∀ x ∈ Ioo a b, HasDerivAt F (g x) x) (hFc : Continuous F) :
    ∫ s in a..b, f s = F b - F a := by
  rw [← ftc hab hg hF hFc]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact hfg x hx

lemma dsqrt {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y => y * √y) (3 / 2 * √x) x := by
  have h := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
  refine HasDerivAt.congr_deriv h ?_
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have := Real.sq_sqrt hx.le
  show 1 * √x + x * (1 / (2 * √x)) = 3 / 2 * √x
  field_simp
  linarith

lemma dsqrt2 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun y => y ^ 2 * √y) (5 / 2 * (x * √x)) x := by
  have h := (hasDerivAt_id x).mul (dsqrt hx)
  have e : (fun y : ℝ => y ^ 2 * √y) = (fun y => id y * (y * √y)) := by
    funext y; show y ^ 2 * √y = y * (y * √y); ring
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  show 1 * (x * √x) + x * (3 / 2 * √x) = 5 / 2 * (x * √x)
  ring

/-! The four variances. -/

lemma tot_xi : (∫ s in (0 : ℝ)..1, (s - s ^ 2) ^ 2) - (∫ s in (0 : ℝ)..1, (s - s ^ 2)) ^ 2 = 1 / 180 := by
  have h1 : ∫ s in (0 : ℝ)..1, (s - s ^ 2) ^ 2 = 1 / 30 := by
    rw [ftc (F := fun s => s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5) zero_le_one (by fun_prop) _ (by fun_prop)]
    · norm_num
    · intro x _
      have h := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add
        ((hasDerivAt_pow 5 x).div_const 5)
      refine HasDerivAt.congr_deriv h ?_
      first | (norm_num; done) | (norm_num; ring)
  have h2 : ∫ s in (0 : ℝ)..1, (s - s ^ 2) = 1 / 6 := by
    rw [ftc (F := fun s => s ^ 2 / 2 - s ^ 3 / 3) zero_le_one (by fun_prop) _ (by fun_prop)]
    · norm_num
    · intro x _
      have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
      refine HasDerivAt.congr_deriv h ?_
      first | (norm_num; done) | (norm_num; ring)
  rw [h1, h2]; norm_num

lemma tot_eta : (∫ s in (0 : ℝ)..1, (s - √s) ^ 2) - (∫ s in (0 : ℝ)..1, (s - √s)) ^ 2 = 1 / 180 := by
  have h1 : ∫ s in (0 : ℝ)..1, (s - √s) ^ 2 = 1 / 30 := by
    rw [ftc (F := fun s => s ^ 3 / 3 + s ^ 2 / 2 - 4 / 5 * (s ^ 2 * √s)) zero_le_one (by fun_prop) _
      (by fun_prop)]
    · norm_num
    · intro x hx
      have h := (((hasDerivAt_pow 3 x).div_const 3).add ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((dsqrt2 hx.1).const_mul (4 / 5))
      refine HasDerivAt.congr_deriv h ?_
      have hq := Real.sq_sqrt hx.1.le
      norm_num
      linear_combination (-1 : ℝ) * hq
  have h2 : ∫ s in (0 : ℝ)..1, (s - √s) = -1 / 6 := by
    rw [ftc (F := fun s => s ^ 2 / 2 - 2 / 3 * (s * √s)) zero_le_one (by fun_prop) _ (by fun_prop)]
    · norm_num
    · intro x hx
      have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((dsqrt hx.1).const_mul (2 / 3))
      refine HasDerivAt.congr_deriv h ?_
      first | (norm_num; done) | (norm_num; ring)
  rw [h1, h2]; norm_num

/-- The partial contrast seen from a non-diseased subject. -/
noncomputable def D (s : ℝ) : ℝ := max 0 (min (3 / 4) s - 1 / 4) - max 0 (min (9 / 16) (s ^ 2) - 1 / 4)

/-- The partial contrast seen from a diseased subject. -/
noncomputable def E (s : ℝ) : ℝ := max 0 (min (3 / 4) s - 1 / 4) - max 0 (min (3 / 4) (√s) - 1 / 2)

lemma D1 {s : ℝ} (h : s ∈ Icc (0 : ℝ) (1 / 4)) : D s = 0 := by
  have h1 := h.1; have h2 := h.2
  rw [D, min_eq_right (by linarith), min_eq_right (by nlinarith), max_eq_left (by linarith),
    max_eq_left (by nlinarith)]; ring

lemma D2 {s : ℝ} (h : s ∈ Icc (1 / 4 : ℝ) (1 / 2)) : D s = s - 1 / 4 := by
  have h1 := h.1; have h2 := h.2
  rw [D, min_eq_right (by linarith), min_eq_right (by nlinarith), max_eq_right (by linarith),
    max_eq_left (by nlinarith)]; ring

lemma D3 {s : ℝ} (h : s ∈ Icc (1 / 2 : ℝ) (3 / 4)) : D s = s - s ^ 2 := by
  have h1 := h.1; have h2 := h.2
  rw [D, min_eq_right (by linarith), min_eq_right (by nlinarith), max_eq_right (by linarith),
    max_eq_right (by nlinarith)]; ring

lemma D4 {s : ℝ} (h : s ∈ Icc (3 / 4 : ℝ) 1) : D s = 3 / 16 := by
  have h1 := h.1; have h2 := h.2
  rw [D, min_eq_left (by linarith), min_eq_left (by nlinarith), max_eq_right (by linarith),
    max_eq_right (by norm_num)]; norm_num

lemma par_xi : 1 / 180 < (∫ s in (0 : ℝ)..1, D s ^ 2) - (∫ s in (0 : ℝ)..1, D s) ^ 2 := by
  have hc : Continuous D := by unfold D; fun_prop
  have hc2 : Continuous (fun s => D s ^ 2) := hc.pow 2
  rw [split4 hc (1 / 4) (1 / 2) (3 / 4), split4 hc2 (1 / 4) (1 / 2) (3 / 4)]
  rw [piece (f := D) (g := fun _ => 0) (F := fun _ => 0) (by norm_num) (fun x hx => D1 hx)
      (by fun_prop) (fun x _ => hasDerivAt_const _ _) (by fun_prop),
    piece (f := D) (g := fun s => s - 1 / 4) (F := fun s => s ^ 2 / 2 - s / 4) (by norm_num)
      (fun x hx => D2 hx) (by fun_prop) _ (by fun_prop),
    piece (f := D) (g := fun s => s - s ^ 2) (F := fun s => s ^ 2 / 2 - s ^ 3 / 3) (by norm_num)
      (fun x hx => D3 hx) (by fun_prop) _ (by fun_prop),
    piece (f := D) (g := fun _ => 3 / 16) (F := fun s => 3 / 16 * s) (by norm_num)
      (fun x hx => D4 hx) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => D s ^ 2) (g := fun _ => 0) (F := fun _ => 0) (by norm_num)
      (fun x hx => by rw [D1 hx]; norm_num)
      (by fun_prop) (fun x _ => hasDerivAt_const _ _) (by fun_prop),
    piece (f := fun s => D s ^ 2) (g := fun s => (s - 1 / 4) ^ 2) (F := fun s => (s - 1 / 4) ^ 3 / 3)
      (by norm_num) (fun x hx => by rw [D2 hx]) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => D s ^ 2) (g := fun s => (s - s ^ 2) ^ 2)
      (F := fun s => s ^ 3 / 3 - s ^ 4 / 2 + s ^ 5 / 5) (by norm_num)
      (fun x hx => by rw [D3 hx]) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => D s ^ 2) (g := fun _ => 9 / 256) (F := fun s => 9 / 256 * s) (by norm_num)
      (fun x hx => by rw [D4 hx]; norm_num) (by fun_prop) _ (by fun_prop)]
  · norm_num
  · intro x _
    exact HasDerivAt.congr_deriv ((hasDerivAt_id x).const_mul (9 / 256 : ℝ)) (by norm_num)
  · intro x _
    have h := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add
      ((hasDerivAt_pow 5 x).div_const 5)
    refine HasDerivAt.congr_deriv h ?_
    first | (norm_num; done) | (norm_num; ring)
  · intro x _
    have h := (((hasDerivAt_id x).sub_const (1 / 4)).pow 3).div_const 3
    refine HasDerivAt.congr_deriv h ?_
    simp only [id]; first | (norm_num; done) | (norm_num; ring)
  · intro x _
    exact HasDerivAt.congr_deriv ((hasDerivAt_id x).const_mul (3 / 16 : ℝ)) (by norm_num)
  · intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
    refine HasDerivAt.congr_deriv h ?_
    first | (norm_num; done) | (norm_num; ring)
  · intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).div_const 4)
    refine HasDerivAt.congr_deriv h ?_
    first | (norm_num; done) | (norm_num; ring)

lemma s14 : √(1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma s916 : √(9 / 16 : ℝ) = 3 / 4 := by
  rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

lemma E1 {s : ℝ} (h : s ∈ Icc (0 : ℝ) (1 / 4)) : E s = 0 := by
  have h1 := h.1; have h2 := h.2
  have h3 := Real.sqrt_le_sqrt h2
  rw [s14] at h3
  rw [E, min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]; ring

lemma E2 {s : ℝ} (h : s ∈ Icc (1 / 4 : ℝ) (9 / 16)) : E s = s - √s + 1 / 4 := by
  have h1 := h.1; have h2 := h.2
  have h3 := Real.sqrt_le_sqrt h1
  have h4 := Real.sqrt_le_sqrt h2
  rw [s14] at h3
  rw [s916] at h4
  rw [E, min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]; ring

lemma E3 {s : ℝ} (h : s ∈ Icc (9 / 16 : ℝ) (3 / 4)) : E s = s - 1 / 2 := by
  have h1 := h.1; have h2 := h.2
  have h3 := Real.sqrt_le_sqrt h1
  rw [s916] at h3
  rw [E, min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_right (by norm_num)]; ring

lemma E4 {s : ℝ} (h : s ∈ Icc (3 / 4 : ℝ) 1) : E s = 1 / 4 := by
  have h1 := h.1; have h2 := h.2
  have h3 := Real.sqrt_le_sqrt (show (9 / 16 : ℝ) ≤ s by linarith)
  rw [s916] at h3
  rw [E, min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by norm_num),
    max_eq_right (by norm_num)]; ring

lemma par_eta : 1 / 180 < (∫ s in (0 : ℝ)..1, E s ^ 2) - (∫ s in (0 : ℝ)..1, E s) ^ 2 := by
  have hc : Continuous E := by unfold E; fun_prop
  have hc2 : Continuous (fun s => E s ^ 2) := hc.pow 2
  rw [split4 hc (1 / 4) (9 / 16) (3 / 4), split4 hc2 (1 / 4) (9 / 16) (3 / 4)]
  rw [piece (f := E) (g := fun _ => 0) (F := fun _ => 0) (by norm_num) (fun x hx => E1 hx)
      (by fun_prop) (fun x _ => hasDerivAt_const _ _) (by fun_prop),
    piece (f := E) (g := fun s => s - √s + 1 / 4)
      (F := fun s => s ^ 2 / 2 - 2 / 3 * (s * √s) + s / 4) (by norm_num)
      (fun x hx => E2 hx) (by fun_prop) _ (by fun_prop),
    piece (f := E) (g := fun s => s - 1 / 2) (F := fun s => s ^ 2 / 2 - s / 2) (by norm_num)
      (fun x hx => E3 hx) (by fun_prop) _ (by fun_prop),
    piece (f := E) (g := fun _ => 1 / 4) (F := fun s => 1 / 4 * s) (by norm_num)
      (fun x hx => E4 hx) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => E s ^ 2) (g := fun _ => 0) (F := fun _ => 0) (by norm_num)
      (fun x hx => by rw [E1 hx]; norm_num)
      (by fun_prop) (fun x _ => hasDerivAt_const _ _) (by fun_prop),
    piece (f := fun s => E s ^ 2) (g := fun s => (s - √s + 1 / 4) ^ 2)
      (F := fun s => s ^ 3 / 3 + 3 / 2 * (s ^ 2 / 2) + 1 / 16 * s - 4 / 5 * (s ^ 2 * √s)
        - 1 / 3 * (s * √s))
      (by norm_num) (fun x hx => by rw [E2 hx]) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => E s ^ 2) (g := fun s => (s - 1 / 2) ^ 2)
      (F := fun s => (s - 1 / 2) ^ 3 / 3) (by norm_num)
      (fun x hx => by rw [E3 hx]) (by fun_prop) _ (by fun_prop),
    piece (f := fun s => E s ^ 2) (g := fun _ => 1 / 16) (F := fun s => 1 / 16 * s) (by norm_num)
      (fun x hx => by rw [E4 hx]; norm_num) (by fun_prop) _ (by fun_prop)]
  · simp only [s14, s916]
    norm_num
  · intro x _
    exact HasDerivAt.congr_deriv ((hasDerivAt_id x).const_mul (1 / 16 : ℝ)) (by norm_num)
  · intro x _
    have h := (((hasDerivAt_id x).sub_const (1 / 2)).pow 3).div_const 3
    refine HasDerivAt.congr_deriv h ?_
    simp only [id]; first | (norm_num; done) | (norm_num; ring)
  · intro x hx
    have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    have h := ((((((hasDerivAt_pow 3 x).div_const 3).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul (3 / 2))).add
      ((hasDerivAt_id x).const_mul (1 / 16))).sub ((dsqrt2 hx0).const_mul (4 / 5)))).sub
      ((dsqrt hx0).const_mul (1 / 3))
    refine HasDerivAt.congr_deriv h ?_
    have hq := Real.sq_sqrt hx0.le
    norm_num
    linear_combination (-1 : ℝ) * hq
  · intro x _
    exact HasDerivAt.congr_deriv ((hasDerivAt_id x).const_mul (1 / 4 : ℝ)) (by norm_num)
  · intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).div_const 2)
    refine HasDerivAt.congr_deriv h ?_
    first | (norm_num; done) | (norm_num; ring)
  · intro x hx
    have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    have h := (((hasDerivAt_pow 2 x).div_const 2).sub ((dsqrt hx0).const_mul (2 / 3))).add
      ((hasDerivAt_id x).div_const 4)
    refine HasDerivAt.congr_deriv h ?_
    first | (norm_num; done) | (norm_num; ring)

lemma exp_hh {t τ : ℝ} {s : ℝ} : Real.exp (-(τ * hh t s)) = Real.exp (τ / t * Real.log s) := by
  congr 1
  rw [hh]; ring

lemma e11 {s : ℝ} (hs : 0 < s) : Real.exp (-(1 * hh 1 s)) = s := by
  rw [exp_hh]; simp [Real.exp_log hs]

lemma e12 {s : ℝ} (hs : 0 < s) : Real.exp (-(1 * hh 2 s)) = √s := by
  rw [exp_hh, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, mul_comm]

lemma e21 {s : ℝ} (hs : 0 < s) : Real.exp (-(2 * hh 1 s)) = s ^ 2 := by
  rw [exp_hh, div_one, two_mul, Real.exp_add, Real.exp_log hs]; ring

lemma e22 {s : ℝ} (hs : 0 < s) : Real.exp (-(2 * hh 2 s)) = s := by
  rw [exp_hh]; simp [Real.exp_log hs]

lemma hh_pos {t : ℝ} (ht : 0 < t) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < hh t w := by
  rw [lt_hh ht hw.1]; simpa using hw.2

lemma part4 : ∃ (P0 P1 : Measure (Fin 2 → ℝ)) (p q : ℝ), IsProbabilityMeasure P0 ∧
      IsProbabilityMeasure P1 ∧
      Admissible P0 P1 p q ∧ (∀ i, lowerCut P0 p i < upperCut P1 q i) ∧
      ∀ l ∈ Ioo (0 : ℝ) 1,
        contrastVar (totalCov P0 P1 l) ![1, -1] < contrastVar (partialCov P0 P1 p q l) ![1, -1] := by
  have hp : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ht0 : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp
  have ht1 : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp
  have hlow : ∀ i, lowerCut (ex ![1, 1]) (3 / 4) i = hh 1 (3 / 4) := by
    intro i
    rw [lowerCut, marg_ex, quantile_hh (ht0 i) hp]
    fin_cases i <;> rfl
  have hup : ∀ i, upperCut (ex ![1, 2]) (1 / 4) i = hh ((![1, 2] : Fin 2 → ℝ) i) (1 / 4) := by
    intro i
    rw [upperCut, marg_ex, quantile_hh (ht1 i) hq]
  have hlt : ∀ i, lowerCut (ex ![1, 1]) (3 / 4) i < upperCut (ex ![1, 2]) (1 / 4) i := by
    intro i
    rw [hlow, hup, lt_hh (ht1 i) (by norm_num)]
    fin_cases i
    · show (1 / 4 : ℝ) < Real.exp (-(1 * hh 1 (3 / 4)))
      rw [e11 (by norm_num)]; norm_num
    · show (1 / 4 : ℝ) < Real.exp (-(2 * hh 1 (3 / 4)))
      rw [e21 (by norm_num)]; norm_num
  refine ⟨ex ![1, 1], ex ![1, 2], 3 / 4, 1 / 4, inferInstance, inferInstance, ⟨hp, hq, ?_, ?_⟩, hlt, ?_⟩
  · intro i x hx
    have hx0 : 0 < x := by
      rcases hx with rfl | hx
      · rw [hlow]; exact hh_pos one_pos hp
      · rw [mem_singleton_iff.1 hx, hup]; exact hh_pos (ht1 i) hq
    rw [marg_ex, marg_ex]
    exact ⟨(smooth_hh (ht0 i) hx0).1, (smooth_hh (ht0 i) hx0).2, (smooth_hh (ht1 i) hx0).1,
      (smooth_hh (ht1 i) hx0).2⟩
  · intro i x
    rw [marg_ex, marg_ex]
    exact ⟨cdf_hh_lt (ht0 i) x, cdf_hh_lt (ht1 i) x⟩
  · intro l hl
    have hl0 : 0 < l⁻¹ := inv_pos.2 hl.1
    have hl1 : 0 < (1 - l)⁻¹ := inv_pos.2 (by linarith [hl.2])
    have hA : 0 ≤ hh 1 (3 / 4) := (hh_pos one_pos hp).le
    rw [totalCov, partialCov, contrast_ex _ _ _ _ (fun _ => MeasurableSet.univ),
      contrast_ex _ _ _ _ (fun _ => measurableSet_Ioc)]
    simp only [hlow, hup, Matrix.cons_val_zero, Matrix.cons_val_one]
    have v1 : V (fun s => phi 1 1 univ s - phi 1 2 univ s) = 1 / 180 := by
      rw [V_congr (g := fun s => s - s ^ 2), tot_xi]
      intro s hs
      rw [phi_univ one_pos one_pos hs, phi_univ two_pos one_pos hs, e11 hs.1, e21 hs.1]
    have v2 : V (fun s => phi 1 1 univ s - phi 2 1 univ s) = 1 / 180 := by
      rw [V_congr (g := fun s => s - √s), tot_eta]
      intro s hs
      rw [phi_univ one_pos one_pos hs, phi_univ one_pos two_pos hs, e11 hs.1, e12 hs.1]
    have v3 : 1 / 180 < V (fun s => phi 1 1 (Ioc (hh 1 (3 / 4)) (hh 1 (1 / 4))) s -
        phi 1 2 (Ioc (hh 1 (3 / 4)) (hh 2 (1 / 4))) s) := by
      rw [V_congr (g := D)]
      · exact par_xi
      intro s hs
      rw [phi_Ioc one_pos hA, phi_Ioc two_pos hA, e11 hs.1, e21 hs.1, e11 (by norm_num),
        e11 (by norm_num), e21 (by norm_num), e22 (by norm_num), D]
      norm_num
    have v4 : 1 / 180 < V (fun s => phi 1 1 (Ioc (hh 1 (3 / 4)) (hh 1 (1 / 4))) s -
        phi 2 1 (Ioc (hh 1 (3 / 4)) (hh 2 (1 / 4))) s) := by
      rw [V_congr (g := E)]
      · exact par_eta
      intro s hs
      rw [phi_Ioc one_pos hA, phi_Ioc one_pos hA, e11 hs.1, e12 hs.1, e11 (by norm_num),
        e11 (by norm_num), e12 (by norm_num), s14, E]
    rw [v1, v2]
    exact add_lt_add (mul_lt_mul_of_pos_left v3 hl0) (mul_lt_mul_of_pos_left v4 hl1)

end example_model

end OMA.P2104c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401_c2.main := by
  refine ⟨?_, ?_, ?_, OMA.P2104c2.part4⟩
  · intro k P0 P1 _ _ p q l h hl i
    exact OMA.P2104c2.part1 P0 P1 p q l h hl i
  · intro P0 P1 _ _ p q l h hl
    exact OMA.P2104c2.part2 P0 P1 p q l h hl
  · intro k P0 P1 _ _ p q l h hl hi c hc
    exact OMA.P2104c2.part3 P0 P1 p q l h hl hi c hc
