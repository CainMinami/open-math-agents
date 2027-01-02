import OMAStatements.S_mo_357943_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_357943_c2
open scoped NNReal ENNReal
namespace AngularProof
variable {n : ℕ} {μ : Measure (E n)}

private lemma bound [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ≠ 0)
    (v : E n) (hv : ‖v‖ = 1) : ray μ v ≤ 1 := by
  calc
    _ ≤ ∫ _ : E n, (1 : ℝ) ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _)
      filter_upwards [h] with x hx
      have hd : ‖dir x‖ = 1 := by
        simp [dir, norm_smul, hx]
      have hi := abs_real_inner_le_norm v (dir x)
      rw [hv, hd, one_mul] at hi
      simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = 1 := by simp

private noncomputable def axis (i : Fin n) : E n := EuclideanSpace.single i 1

private lemma unit (i : Fin n) : ‖axis i‖ = 1 := by simp [axis]

private lemma sharp (i : Fin n) (σ : ℝ≥0) (hs : 0 < σ) :
    ∃ μ : Measure (E n), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ≠ 0) ∧ subG μ σ ∧ largest μ = 1 := by
  let a := (σ : ℝ) • axis i
  have hp : 0 < (σ : ℝ) := by exact_mod_cast hs
  have ha : ‖a‖ = (σ : ℝ) := by simp [a, norm_smul, unit]
  have h0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ hp : 0 < ‖a‖)
  let ν := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac (-a))
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.add_apply, ENNReal.inv_two_add_inv_two]
  have supp : ∀ᵐ x ∂ν, x = a ∨ x = -a := by
    simp [ae_iff, ν, Measure.add_apply, Measure.dirac_apply]
  have hn : ∀ᵐ x ∂ν, x ≠ 0 := by
    filter_upwards [supp] with x hx
    rcases hx with rfl | rfl <;> simp [h0]
  have eval (f : E n → ℝ) :
      (∫ x, f x ∂ν) = (f a + f (-a)) / 2 := by
    unfold ν
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
    simp
    <;> ring
  refine ⟨ν, hν, hn, ?_, le_antisymm ?_ ?_⟩
  · intro v hv
    have hc : (‖(σ : ℝ) - -(σ : ℝ)‖₊ / 2) = σ := by
      apply NNReal.eq
      rw [NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by linarith)]
      norm_num
      <;> ring
    rw [← hc]
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    · exact (continuous_const.inner continuous_id).aemeasurable
    · filter_upwards [supp] with x hx
      have hh := abs_real_inner_le_norm v x
      have hx' : ‖x‖ = (σ : ℝ) := by rcases hx with rfl | rfl <;> simp [ha]
      rw [hv, hx', one_mul] at hh
      exact abs_le.mp hh
    · rw [eval]
      simp
  · apply csSup_le
    · exact ⟨_, axis i, unit i, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact bound hn v hv
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact bound hn v hv
    · refine ⟨axis i, unit i, ?_⟩
      have hd : dir a = axis i := by
        unfold dir
        rw [ha]
        exact inv_smul_smul₀ hp.ne' _
      have hm : dir (-a) = -axis i := by rw [← hd]; simp [dir]
      unfold ray
      rw [eval]
      norm_num [hd, hm, inner_neg_right, real_inner_self_eq_norm_sq, unit]

open scoped RealInnerProductSpace
private lemma sphere [IsProbabilityMeasure μ] (hu : uniformSphere μ)
    (hn : 0 < n) (v : E n) (hv : ‖v‖ = 1) : ray μ v = 1 / (n : ℝ) := by
  have he (i : Fin n) : (∫ x, (x i)^2 ∂μ) = ray μ v := by
    let T := (ℝ ∙ (axis i - v))ᗮ.reflection
    have ht : T (axis i) = v := Submodule.reflection_sub ((unit i).trans hv.symm)
    unfold ray
    conv_rhs => rw [← (hu.2 T).integral_comp T.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards [hu.1] with x hx
    have hd : dir (T x) = T x := by simp [dir, hx]
    rw [hd, ← ht, T.inner_map_map]
    simp [axis, EuclideanSpace.inner_single_left]
  have hi (i : Fin n) : Integrable (fun x : E n => (x i)^2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    filter_upwards [hu.1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := Finset.single_le_sum (f := fun j => (x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [← EuclideanSpace.real_norm_sq_eq, hx] using h
  apply (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).2
  calc
    _ = ∑ i : Fin n, ∫ x, (x i)^2 ∂μ := by simp [he, mul_comm]
    _ = ∫ x, ∑ i : Fin n, (x i)^2 ∂μ :=
      (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = ∫ _ : E n, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu.1] with x hx
      simp [← EuclideanSpace.real_norm_sq_eq, hx]
    _ = 1 := by simp

private lemma test (m : ℝ) (h : 100000000 ≤ m) :
    ∃ δ ∈ Set.Icc (0 : ℝ) 1,
      (1 - δ^2) * Real.exp (-(m - 1) / 4 * δ) + δ^2 < 1 / m := by
  let s := Real.sqrt m
  have hm : 0 < m := by linarith
  have hs : 0 < s := by unfold s; positivity
  have hsq : s^2 = m := Real.sq_sqrt hm.le
  have hs' : 10000 ≤ s := by nlinarith
  let t := (m - 1) / (32 * s)
  have ht : s / 32 ≤ Real.exp t := by
    refine le_trans ?_ (Real.add_one_le_exp t)
    unfold t
    field_simp
    nlinarith
  have hb : 2 * m < Real.exp (4 * t) := by
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_nat_mul]
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← hsq]
    nlinarith [mul_pos (sq_pos_of_pos hs) (show 0 < s^2 - 2097152 by nlinarith)]
  refine ⟨1 / (2 * s), ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩, ?_⟩
  rw [show -(m - 1) / 4 * (1 / (2 * s)) = -(4 * t) by unfold t; ring,
    Real.exp_neg]
  have he : (Real.exp (4 * t))⁻¹ < 1 / (2 * m) := by
    simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity : 0 < 2 * m) hb
  have hd : (1 / (2 * s)) ^ 2 = 1 / (4 * m) := by rw [← hsq]; ring
  rw [hd]
  calc
    _ ≤ (Real.exp (4 * t))⁻¹ + 1 / (4 * m) := by
      exact add_le_add_left (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))) _
    _ < 1 / (2 * m) + 1 / (4 * m) := by gcongr
    _ < 1 / m := by field_simp; linarith

end AngularProof
open AngularProof

theorem OMA.solution : type_of% @OMA.S_mo_357943_c2.main := by
  intro n hn
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨?_, sharp i, ?_⟩
  · intro μ hμ h
    apply csSup_le
    · exact ⟨_, axis i, unit i, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact bound h v hv
  · intro μ hμ hu
    have eq : largest μ = 1 / (n : ℝ) := by
      unfold largest
      have eqs : {r : ℝ | ∃ v : E n, ‖v‖ = 1 ∧ ray μ v = r} = {1 / (n : ℝ)} := by
        ext r
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact sphere hu (by omega) v hv
        · rintro (rfl : r = 1 / (n : ℝ))
          exact ⟨axis i, unit i, sphere hu (by omega) _ (unit i)⟩
      rw [eqs, csSup_singleton]
    refine ⟨eq, fun h => ?_⟩
    rw [eq]
    exact test _ (by exact_mod_cast h)

