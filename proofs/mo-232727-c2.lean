import OMAStatements.S_mo_232727_c2
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_232727_c2
open scoped NNReal

private noncomputable def y (s : ℝ) := (1 + 2*s)⁻¹

private lemma cy : ContinuousOn y (Set.Ici 0) := by
  exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
    (by intro s hs; change 0 ≤ s at hs; dsimp; linarith)

private lemma drift (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, -2 * y s ^ 2) = y t - y 0 := by
  have sub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht]
    exact fun _ h => h.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    have h : 0 ≤ s := sub hs
    unfold y
    convert ((hasDerivAt_const s (1 : ℝ)).add
      ((hasDerivAt_id' s).const_mul 2)).inv (by dsimp; linarith) using 1
    all_goals first | rfl | (simp only [Pi.add_apply, inv_pow] <;> ring)
  · exact (continuousOn_const.mul ((cy.mono sub).pow 2)).intervalIntegrable

private lemma fixed {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (v : Ω → ℝ) :
    TendstoInMeasure P (fun _ : ℕ => v) atTop v := by
  intro ε h
  simp [not_le.mpr h]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_232727_c2.main := by
  intro Ω m P hp B hB
  have hc : Coupled P B (fun _ _ => 0) (fun t _ => y t) := by
    refine ⟨⟨Eventually.of_forall fun _ => continuousOn_const,
      fun _ _ => measurable_const⟩, ⟨Eventually.of_forall fun _ => cy,
      fun _ _ => measurable_const⟩, ?_, ?_⟩
    · intro t ht
      simp; exact fixed P (fun _ => (0 : ℝ))
    · intro t ht
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, drift t ht, sub_self]
      exact fixed P (fun _ => 0)
  refine ⟨_, _, rfl, hc, ?_⟩
  rintro ⟨f,g,_,_,he⟩
  have eqn (t : ℝ) (ht : 0 ≤ t) : y t - y 0 - t * f 0 = 0 := by
    have e := he t ht
    have last (n : ℕ) : grid t n (n+1) = t := by
      unfold grid
      push_cast
      field_simp
    have sums (n : ℕ) (ω : Ω) :
        (∑ i ∈ Finset.range (n+1), g 0 *
          (B (grid t n (i+1)).toNNReal ω - B (grid t n i).toNNReal ω)) =
        g 0 * (B t.toNNReal ω - B 0 ω) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => B (grid t n i).toNNReal ω)]
      simp [last, show grid t n 0 = 0 by simp [grid]]
    simp only [sums, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at e
    have ae := tendstoInMeasure_ae_unique e (fixed P _)
    have hi := integral_congr_ae ae
    rw [integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub (hB.toIsPreBrownianReal.integrable_eval _) (hB.toIsPreBrownianReal.integrable_eval _),
      hB.toIsPreBrownianReal.integral_eval, hB.toIsPreBrownianReal.integral_eval,
      sub_zero, mul_zero] at hi
    exact hi
  have a := eqn 1 (by norm_num)
  have b := eqn 2 (by norm_num)
  norm_num [y] at a b
  linarith
