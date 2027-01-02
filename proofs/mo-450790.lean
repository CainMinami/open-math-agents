import OMAStatements.S_mo_450790

open OMA.S_mo_450790
open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.P_mo_450790

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

-- Moving rank-one matrix units suffice. Their reverse product is fixed.
noncomputable def U (i j : ℤ) : Operators :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j)

lemma unit_apply (i j : ℤ) (v : H) : U i j v = lp.single 2 i (v j) := rfl

lemma const_adm (u : Operators) : admissible (fun _ => u) :=
  ⟨stronglyMeasurable_const, ‖u‖, fun _ => le_rfl⟩

lemma mul_adm {f g : OperatorFunctions} (hf : admissible f) (hg : admissible g) :
    admissible (f*g) := by
  obtain ⟨hmf, A, hA⟩ := hf
  obtain ⟨hmg, B, hB⟩ := hg
  exact ⟨hmf.mul hmg, A*B, fun x => (norm_mul_le _ _).trans
    (mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x)))⟩

noncomputable def gate (q : ℚ × ℚ) : OperatorFunctions :=
  (Ioo (q.1 : ℝ) (q.2 : ℝ)).indicator (fun _ => 1)

lemma gate_adm (q : ℚ × ℚ) : admissible (gate q) := by
  refine ⟨stronglyMeasurable_const.indicator measurableSet_Ioo, ‖(1 : Operators)‖, ?_⟩
  intro x
  by_cases hx : x ∈ Ioo (q.1 : ℝ) (q.2 : ℝ)
  · simp [gate, Set.indicator_of_mem hx]
  · simp [gate, Set.indicator_of_notMem hx]

noncomputable def idx (t x : ℝ) : ℤ := ⌊(|x-t|)⁻¹⌋

lemma idx_meas (t : ℝ) : Measurable (idx t) := by
  unfold idx
  fun_prop

lemma unit_adm (t : ℝ) (a b : ℤ → ℤ) :
    admissible (fun x => U (a (idx t x)) (b (idx t x))) := by
  refine ⟨(continuous_of_discreteTopology : Continuous (fun i => U (a i) (b i))).comp_stronglyMeasurable
    (idx_meas t).stronglyMeasurable, 1, fun x => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [unit_apply, lp.norm_single (by norm_num), one_mul]
  exact lp.norm_apply_le_norm (by norm_num) _ _

end OMA.P_mo_450790

open OMA.P_mo_450790

theorem OMA.solution : type_of% @OMA.S_mo_450790.main := by
  classical
  rintro ⟨L, hrep, heq, hmul, _⟩
  let p : ℤ → OperatorFunctions := fun i _ => U 0 i
  have hp : ∀ i, admissible (p i) := fun i => const_adm _
  have hz : admissible (0 : OperatorFunctions) := const_adm 0
  have hπ : ∀ᵐ t ∂probability, ∀ i, L (p i) t = U 0 i :=
    ae_all_iff.2 (fun i => hrep _ (hp i))
  have hg : ∀ᵐ t ∂probability, ∀ q, L (gate q) t = gate q t :=
    ae_all_iff.2 (fun q => hrep _ (gate_adm q))
  have hnonzero : probability ≠ 0 := by
    intro h
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp [probability, Real.volume_Icc] at this
  let _ : NeBot (ae probability) := ae_neBot.2 hnonzero
  obtain ⟨t, ht, hgt, hzt⟩ := (hπ.and (hg.and (hrep _ hz))).exists
  let f : OperatorFunctions := fun x => U (idx t x) 0
  let g : OperatorFunctions := fun x => U 0 (idx t x)
  have hf : admissible f := unit_adm t id (fun _ => 0)
  have hg' : admissible g := unit_adm t (fun _ => 0) id
  have vanish (i : ℤ) : U 0 i * L f t = 0 := by
    let N : ℤ := |i| + 1
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; positivity)
    obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - (N : ℝ)⁻¹ < t by linarith [inv_pos.mpr hN])
    obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + (N : ℝ)⁻¹ by linarith [inv_pos.mpr hN])
    let q : ℚ × ℚ := (a,b)
    have hq : gate q t = 1 := Set.indicator_of_mem (show t ∈ Ioo (a : ℝ) (b : ℝ) from ⟨hat, htb⟩) _
    have hlocal : (p i * f) * gate q =ᵐ[probability] 0 := by
      have hne : ∀ᵐ x ∂probability, x ≠ t := by
        unfold probability
        exact Measure.ae_ne _ _
      filter_upwards [hne] with x hxt
      change (U 0 i * U (idx t x) 0) * gate q x = 0
      by_cases hx : x ∈ Ioo (a : ℝ) (b : ℝ)
      · have hd : 0 < |x-t| := abs_pos.mpr (sub_ne_zero.mpr hxt)
        have hdist : |x-t| ≤ (N : ℝ)⁻¹ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hidx : N ≤ idx t x := Int.le_floor.mpr ((le_inv_comm₀ hN hd).2 hdist)
        have hk : i ≠ idx t x := by have := le_abs_self i; dsimp [N] at hidx; omega
        have hzero : U 0 i * U (idx t x) 0 = 0 := by
          ext v : 1
          change U 0 i (U (idx t x) 0 v) = 0
          rw [unit_apply,unit_apply,lp.single_apply_ne _ _ _ hk,lp.single_zero]
        rw [hzero,zero_mul]
      · rw [show gate q x = 0 from Set.indicator_of_notMem hx _,mul_zero]
    have he := heq _ _ (mul_adm (mul_adm (hp i) hf) (gate_adm q)) hz hlocal
    rw [hmul _ _ (mul_adm (hp i) hf) (gate_adm q), hmul _ _ (hp i) hf] at he
    have hv := congrFun he t
    change (L (p i) t * L f t) * L (gate q) t = L 0 t at hv
    rwa [ht i, hgt q, hq, mul_one, hzt] at hv
  have hLf : L f t = 0 := by
    ext v : 1
    apply lp.ext
    funext i
    have e := congrArg (fun u : Operators => u v 0) (vanish i)
    change U 0 i (L f t v) 0 = 0 at e
    rwa [unit_apply,lp.single_apply_self] at e
  have prod : g * f = p 0 := by
    funext x
    ext v : 1
    change U 0 (idx t x) (U (idx t x) 0 v) = U 0 0 v
    rw [unit_apply,unit_apply,unit_apply,lp.single_apply_self]
  have e := hmul g f hg' hf
  rw [prod] at e
  have hv := congrFun e t
  change L (p 0) t = L g t * L f t at hv
  rw [ht, hLf, mul_zero] at hv
  have hh := congrArg (fun u : Operators => u (lp.single 2 (0 : ℤ) 1) 0) hv
  simp [unit_apply] at hh

