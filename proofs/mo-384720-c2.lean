import OMAStatements.S_mo_384720_c2

open MeasureTheory Filter Topology OMA.S_mo_384720_c2
open scoped Matrix.Norms.L2Operator ENNReal

namespace ShiftEscape

private theorem direction {n : ℕ} (M : Mat n) (i : Fin n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v‖ = sv M i := by
  let T := Matrix.toEuclideanLin M
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let S := T.isSymmetric_adjoint_comp_self
  let v := S.eigenvectorBasis hn i
  have hv : ‖v‖ = 1 := (S.eigenvectorBasis hn).norm_eq_one i
  refine ⟨v, hv, ?_⟩
  change ‖T v‖ = T.singularValues i.val
  have he : LinearMap.adjoint T (T v) = S.eigenvalues hn i • v := by
    exact S.apply_eigenvectorBasis hn i
  have hsq : ‖T v‖ ^ 2 = T.singularValues i.val ^ 2 := by
    rw [T.sq_singularValues_fin hn i, ← real_inner_self_eq_norm_sq,
      ← LinearMap.adjoint_inner_left, he, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  nlinarith [T.singularValues_nonneg i.val, norm_nonneg (T v)]

private theorem bound {n : ℕ} (B : Mat n) (c : ℝ) (i : Fin n) :
    c - ‖B‖ ≤ sv (B + c • (1 : Mat n)) i := by
  obtain ⟨v, hv, h⟩ := direction (B + c • (1 : Mat n)) i
  rw [← h, map_add, map_smul, map_one, add_apply, smul_apply,
    one_apply_eq_self, add_comm]
  refine le_trans ?_ (norm_sub_le_norm_add _ _)
  have hB := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) B).le_opNorm v
  rw [hv, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hB
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
  exact sub_le_sub (le_abs_self c) hB

private theorem tails (n : ℕ) :
    ∃ r : ℕ, law {ω | (r : ℝ) < ‖noise n ω‖} ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  have : IsProbabilityMeasure law := by unfold law; infer_instance
  have hs (a : Fin 3) : Continuous (sample n a) :=
    continuous_matrix fun i j => continuous_apply (n, a, i.val, j.val)
  have hc : Continuous (noise n) := ((hs 0).mul (hs 1)).add (hs 2)
  let E := fun r : ℕ => {ω | (r : ℝ) < ‖noise n ω‖}
  have hm : Antitone E := by
    intro a b hab ω h
    exact lt_of_le_of_lt (show (a : ℝ) ≤ b by exact_mod_cast hab) (show (b : ℝ) < ‖noise n ω‖ from h)
  have h0 : (⋂ r, E r) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω h
    obtain ⟨r, hr⟩ := exists_nat_gt ‖noise n ω‖
    exact hr.not_gt (Set.mem_iInter.mp h r)
  have ht := tendsto_measure_iInter_atTop (μ := law) (s := E)
    (fun r => (measurableSet_lt measurable_const hc.norm.measurable).nullMeasurableSet)
    hm ⟨0, measure_ne_top _ _⟩
  rw [h0, measure_empty] at ht
  have hp : (0 : ℝ≥0∞) < 2⁻¹ ^ n :=
    pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  exact ⟨r, hr.le⟩

private theorem noLimit (M : ∀ n, Mat n)
    (h : ∀ b : ℝ, ∀ᶠ n in atTop, ∀ i : Fin n, b < sv (M n) i) :
    ¬ ∃ ν : ProbabilityMeasure ℝ, WeakLimit (fun n => empirical (M n)) ν := by
  rintro ⟨ν, hν⟩
  have hz (k : ℕ) : (ν : Measure ℝ) (Set.Iio (k : ℝ)) = 0 := by
    have he : ∀ᶠ n in atTop, empirical (M n) (Set.Iio (k : ℝ)) = 0 := by
      filter_upwards [h k] with n hn
      rw [empirical, Measure.smul_apply, Measure.finsetSum_apply]
      have hd (i : Fin n) : Measure.dirac (sv (M n) i) (Set.Iio (k : ℝ)) = 0 := by
        simp [(hn i).not_gt]
      simp [hd]
    have hl := hν _ (isOpen_Iio (a := (k : ℝ)))
    rw [liminf_congr he, liminf_const] at hl
    exact nonpos_iff_eq_zero.mp hl
  have hu : (⋃ k : ℕ, Set.Iio (k : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (exists_nat_gt x)
  have H := measure_iUnion_null hz
  rw [hu, measure_univ] at H
  exact one_ne_zero H

end ShiftEscape

open ShiftEscape

theorem OMA.solution : type_of% @OMA.S_mo_384720_c2.main := by
  choose r hr using tails
  let c : ℕ → ℝ := fun n => (r n : ℝ) + n
  refine ⟨c, ?_⟩
  have hf : (∑' n, law {ω | (r n : ℝ) < ‖noise n ω‖}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hr)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hf] with ω hω
  have he : ∀ b : ℝ, ∀ᶠ n in atTop, ∀ i : Fin n, b < sv (R c n ω) i := by
    intro b
    filter_upwards [hω, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with n hn hb
    intro i
    have hB : ‖noise n ω‖ ≤ (r n : ℝ) := le_of_not_gt hn
    apply lt_of_lt_of_le _ (bound (noise n ω) (c n) i)
    dsimp [c]
    linarith
  exact ⟨he, noLimit (fun n => R c n ω) he⟩
