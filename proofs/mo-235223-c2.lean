import OMAStatements.S_mo_235223_c2
import Mathlib

namespace P235223
open MeasureTheory Set OMA.S_mo_235223_c2

/-- first coordinate is the strict minimum -/
def B (k : ℕ) : Set (ℝ × (Fin k → ℝ)) :=
  {p | p.1 ∈ Ioo (-1 : ℝ) 1 ∧ ∀ j, p.2 j ∈ Ioo p.1 (min (p.1 + 1) 1)}

lemma B_meas (k : ℕ) : MeasurableSet (B k) := by
  have : B k = {p | p.1 ∈ Ioo (-1 : ℝ) 1} ∩
      ⋂ j, ({p : ℝ × (Fin k → ℝ) | p.1 < p.2 j} ∩ {p | p.2 j < min (p.1 + 1) 1}) := by
    ext p; simp [B]
  rw [this]
  refine (IsOpen.inter (isOpen_Ioo.preimage continuous_fst) ?_).measurableSet
  refine isOpen_iInter_of_finite fun j => (isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_) <;> fun_prop

lemma int_val (k : ℕ) : ∫ m in (-1 : ℝ)..1, (min (m + 1) 1 - m) ^ k = 1 + 1 / ((k : ℝ) + 1) := by
  have hc : Continuous fun m : ℝ => (min (m + 1) 1 - m) ^ k := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  congr 1
  · have : ∫ m in (-1 : ℝ)..0, (min (m + 1) 1 - m) ^ k = ∫ m in (-1 : ℝ)..0, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun m hm => ?_
      rw [uIcc_of_le (by norm_num)] at hm
      have h : min (m + 1) 1 = m + 1 := min_eq_left (by linarith [hm.2])
      simp [h]
    rw [this]; simp
  · have : ∫ m in (0 : ℝ)..1, (min (m + 1) 1 - m) ^ k = ∫ m in (0 : ℝ)..1, (1 - m) ^ k := by
      refine intervalIntegral.integral_congr fun m hm => ?_
      rw [uIcc_of_le (by norm_num)] at hm
      have h : min (m + 1) 1 = 1 := min_eq_right (by linarith [hm.1])
      simp only [h]
    rw [this, intervalIntegral.integral_comp_sub_left (fun x => x ^ k) 1]
    simp

lemma B_vol (k : ℕ) : volume (B k) = ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := by
  have hc : Continuous fun m : ℝ => (min (m + 1) 1 - m) ^ k := by fun_prop
  have hnn : ∀ m ∈ Ioo (-1 : ℝ) 1, 0 ≤ min (m + 1) 1 - m := fun m hm => by
    rw [sub_nonneg]; exact le_min (by linarith) hm.2.le
  rw [Measure.volume_eq_prod, Measure.prod_apply (B_meas k)]
  have h1 : ∀ m : ℝ, volume (Prod.mk m ⁻¹' B k) =
      (Ioo (-1 : ℝ) 1).indicator (fun m => ENNReal.ofReal ((min (m + 1) 1 - m) ^ k)) m := by
    intro m
    by_cases hm : m ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hm]
      have : Prod.mk m ⁻¹' B k = Set.pi univ fun _ : Fin k => Ioo m (min (m + 1) 1) := by
        ext y
        constructor
        · intro h j _; exact h.2 j
        · intro h; exact ⟨hm, fun j => h j trivial⟩
      rw [this, Real.volume_pi_Ioo]
      simp [ENNReal.ofReal_pow (hnn m hm)]
    · rw [indicator_of_notMem hm]
      have : Prod.mk m ⁻¹' B k = ∅ := by
        ext y
        exact ⟨fun h => hm h.1, fun h => h.elim⟩
      rw [this, measure_empty]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal, ← int_val,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  · exact (hc.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    exact pow_nonneg (hnn m hm) k

lemma tie_null {n : ℕ} {i j : Fin n} (hij : i ≠ j) : volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have h : {x : Fin n → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin n → ℝ)) := by
    ext x; simp [L, sub_eq_zero]
  rw [h]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  simp [L, Pi.single_apply, hij.symm] at this

/-- the part of the configuration space where the `i`-th point is the leftmost one -/
def A (k : ℕ) (i : Fin (k + 1)) : Set (Fin (k + 1) → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' B k

lemma mem_A {k : ℕ} {i : Fin (k + 1)} {x : Fin (k + 1) → ℝ} :
    x ∈ A k i ↔ x i ∈ Ioo (-1 : ℝ) 1 ∧ ∀ j, j ≠ i → x j ∈ Ioo (x i) (min (x i + 1) 1) := by
  have : x ∈ A k i ↔ x i ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ j : Fin k, x (i.succAbove j) ∈ Ioo (x i) (min (x i + 1) 1) := Iff.rfl
  rw [this]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j => h _ (Fin.succAbove_ne i j)⟩
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  exact h l

lemma line_vol (k : ℕ) : volume (config ℝ (k + 1)) = (k : ENNReal) + 2 := by
  have hA : ∀ i, volume (A k i) = ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) := fun i => by
    rw [← B_vol]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).measure_preimage
      (B_meas k).nullMeasurableSet
  have hAm : ∀ i, MeasurableSet (A k i) := fun i =>
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).measurable (B_meas k)
  have hsub : (⋃ i, A k i) ⊆ config ℝ (k + 1) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_A.1 hi
    have h4 : ∀ j, x i ≤ x j ∧ x j < x i + 1 ∧ x j < 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; exact ⟨le_rfl, by linarith, h2⟩
      · obtain ⟨h5, h6⟩ := h3 j hj
        rw [lt_min_iff] at h6
        exact ⟨h5.le, h6.1, h6.2⟩
    refine ⟨fun j => ?_, fun j l => ?_⟩
    · rw [Real.norm_eq_abs, abs_lt]; obtain ⟨a, b, c⟩ := h4 j; constructor <;> linarith
    · rw [Real.norm_eq_abs, abs_lt]
      obtain ⟨a, b, c⟩ := h4 j
      obtain ⟨a', b', c'⟩ := h4 l
      constructor <;> linarith
  have hsup : config ℝ (k + 1) ⊆ (⋃ i, A k i) ∪
      ⋃ q : {q : Fin (k + 1) × Fin (k + 1) // q.1 ≠ q.2}, {x | x q.1.1 = x q.1.2} := by
    intro x hx
    by_cases ht : ∃ i j, i ≠ j ∧ x i = x j
    · obtain ⟨i, j, hij, h⟩ := ht
      exact Or.inr (mem_iUnion.2 ⟨⟨(i, j), hij⟩, h⟩)
    · push Not at ht
      left
      obtain ⟨i, hi⟩ := Finite.exists_min x
      have h1 : ∀ j, -1 < x j ∧ x j < 1 := fun j => abs_lt.1 (hx.1 j)
      refine mem_iUnion.2 ⟨i, mem_A.2 ⟨h1 i, fun j hj => ⟨lt_of_le_of_ne (hi j) (ht i j hj.symm), ?_⟩⟩⟩
      have h2 := (abs_lt.1 (hx.2 j i)).2
      exact lt_min (by linarith) (h1 j).2
  have hnull : volume (⋃ q : {q : Fin (k + 1) × Fin (k + 1) // q.1 ≠ q.2},
      {x : Fin (k + 1) → ℝ | x q.1.1 = x q.1.2}) = 0 :=
    measure_iUnion_null fun q => tie_null q.2
  have h1 : volume (config ℝ (k + 1)) = volume (⋃ i, A k i) := by
    refine le_antisymm ?_ (measure_mono hsub)
    refine (measure_mono hsup).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  have hdisj : Pairwise (Function.onFun Disjoint (A k)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    exact lt_asymm ((mem_A.1 hx).2 j hij.symm).1 ((mem_A.1 hx').2 i hij).1
  rw [h1, measure_iUnion hdisj hAm, tsum_fintype]
  simp_rw [hA]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  have : (((k + 1 : ℕ) : ℝ) * (1 + 1 / ((k : ℝ) + 1))) = ((k + 2 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, ENNReal.ofReal_natCast]; push_cast; rfl

/-! ### cubes -/

lemma open_config (E : Type) [NormedAddCommGroup E] (n : ℕ) : IsOpen (config E n) := by
  have : config E n = (⋂ i, {x | ‖x i‖ < 1}) ∩ ⋂ i, ⋂ j, {x | ‖x i - x j‖ < 1} := by
    ext x; simp [config]
  rw [this]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt ?_ ?_).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt ?_ ?_) <;> fun_prop

lemma cube_step (n d : ℕ) : volume (config (Fin (d + 1) → ℝ) n) =
    volume (config ℝ n) * volume (config (Fin d → ℝ) n) := by
  let e1 : (Fin n → Fin (d + 1) → ℝ) → (Fin n → ℝ × (Fin d → ℝ)) :=
    fun x i => MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 (x i)
  have h1 : MeasurePreserving e1 volume volume :=
    volume_preserving_pi fun _ => volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin n)
  have h3 := (h2.comp h1).measure_preimage
    (((open_config ℝ n).prod (open_config (Fin d → ℝ) n)).measurableSet.nullMeasurableSet)
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h3
  rw [← h3]
  congr 1
  ext x
  have hn : ∀ y : Fin (d + 1) → ℝ, ‖y‖ < 1 ↔ ‖y 0‖ < 1 ∧ ‖fun j : Fin d => y j.succ‖ < 1 := by
    intro y
    rw [pi_norm_lt_iff one_pos, pi_norm_lt_iff one_pos, Fin.forall_fin_succ]
  have hR : x ∈ ((MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin d → ℝ) (Fin n)) ∘ e1) ⁻¹'
      (config ℝ n ×ˢ config (Fin d → ℝ) n) ↔
      ((∀ i, ‖x i 0‖ < 1) ∧ ∀ i j, ‖x i 0 - x j 0‖ < 1) ∧
      ((∀ i, ‖fun l : Fin d => x i l.succ‖ < 1) ∧
        ∀ i j, ‖(fun l : Fin d => x i l.succ) - fun l : Fin d => x j l.succ‖ < 1) := Iff.rfl
  rw [hR]
  have hL : x ∈ config (Fin (d + 1) → ℝ) n ↔
      (∀ i, ‖x i‖ < 1) ∧ ∀ i j, ‖x i - x j‖ < 1 := Iff.rfl
  rw [hL]
  simp only [hn, forall_and]
  have hs : ∀ i j, (fun l : Fin d => (x i - x j) l.succ) =
    (fun l : Fin d => x i l.succ) - fun l : Fin d => x j l.succ := fun _ _ => rfl
  simp only [hs, Pi.sub_apply]
  tauto

lemma cube_vol (k d : ℕ) : volume (config (Fin d → ℝ) (k + 1)) = ((k : ENNReal) + 2) ^ d := by
  induction d with
  | zero =>
    have : config (Fin 0 → ℝ) (k + 1) = Set.pi univ fun _ => univ := by
      ext x
      have h0 : ∀ y : Fin 0 → ℝ, ‖y‖ < 1 := fun y => by
        rw [Subsingleton.elim y 0, norm_zero]; exact one_pos
      exact ⟨fun _ i _ => trivial, fun _ => ⟨fun i => h0 _, fun i j => h0 _⟩⟩
    rw [this, volume_pi_pi]
    simp [volume_pi, Measure.pi_of_empty]
  | succ d ih => rw [cube_step, ih, line_vol, pow_succ']

lemma cube_f (k d : ℕ) : f (Fin d → ℝ) (k + 1) = ((k : ENNReal) + 2) ^ d := by
  unfold f
  rw [cube_vol, Real.volume_pi_ball _ (by norm_num)]
  simp

lemma eucl_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖WithLp.ofLp x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs, Pi.norm_def, Real.nnnorm_abs]

lemma eucl_f (n : ℕ) : f (EuclideanSpace ℝ (Fin 1)) n = f (Fin 1 → ℝ) n := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have h2 : MeasurePreserving (fun (x : Fin n → EuclideanSpace ℝ (Fin 1)) i => WithLp.ofLp (x i))
      volume volume := volume_preserving_pi fun _ => h1
  unfold f
  congr 1
  · rw [← h2.measure_preimage (open_config _ n).measurableSet.nullMeasurableSet]
    congr 1
    ext x
    simp only [config, mem_preimage, Set.mem_ofPred_eq, ← WithLp.ofLp_sub, eucl_norm]
  · rw [← h1.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    congr 2
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, eucl_norm]

end P235223

open P235223 OMA.S_mo_235223_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235223_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h : (((k + 1 : ℕ) : ENNReal) + 1) = (k : ENNReal) + 2 := by
    push_cast; rw [add_assoc, one_add_one_eq_two]
  rw [h]
  exact ⟨by rw [eucl_f, cube_f, pow_one], fun d => cube_f k d⟩
