import OMAStatements.S_mo_146193_c2

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
namespace OMA.S_mo_146193_c2
variable {n : ℕ}

private lemma diagonal (n : ℕ) :
    (fun i : Fin n × Fin n => if i.1 = i.2 then (1 : ℝ) else 0) ∈ contractions n := by
  constructor
  · intro i
    dsimp; split <;> simp
  intro a b
  simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]

local instance : Nonempty (contractions n) := ⟨⟨_, diagonal n⟩⟩

private lemma bounded (x : E n) :
    BddAbove (range fun q : contractions n => |∑ i, q.val i * x i|) := by
  refine ⟨∑ i, |x i|, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (q.property.1 i)

private lemma sublevel (x : E n) (t : ℝ) :
    singularSum x ≤ t ↔ ∀ q : contractions n, |∑ i, q.val i * x i| ≤ t :=
  ciSup_le_iff (bounded x)

private lemma measurable_sum (n : ℕ) : Measurable (@singularSum n) := by
  apply measurable_of_Iic
  intro t
  have h : (@singularSum n) ⁻¹' Iic t =
      ⋂ q : contractions n, {x : E n | |∑ i, q.val i * x i| ≤ t} := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq, sublevel]
  rw [h]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro q
  exact isClosed_le (by fun_prop) continuous_const

private lemma positive (u : sphere (0 : E n) 1) : 0 < singularSum u.val := by
  have hu : ‖u.val‖ = 1 := by simp
  obtain ⟨k, hk⟩ : ∃ k, u.val k ≠ 0 := by
    by_contra! h
    have hz : u.val = 0 := by ext i; exact h i
    simp [hz] at hu
  let q : Fin n × Fin n → ℝ := fun i => if k = i then 1 else 0
  have hq : q ∈ contractions n := by
    constructor
    · intro i
      unfold q
      split <;> simp
    intro a b
    simp only [q, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine le_trans ?_ (add_le_add
      (Finset.single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k.1))
      (Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k.2)))
    rw [abs_mul]
    nlinarith [sq_nonneg (|a k.1| - |b k.2|), sq_abs (a k.1), sq_abs (b k.2)]
  refine lt_of_lt_of_le ?_ (le_ciSup (bounded u.val) (⟨q, hq⟩ : contractions n))
  simpa [q, ite_mul] using abs_pos.mpr hk

private lemma scale (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    singularSum (r • x) = r * singularSum x := by
  unfold singularSum
  rw [Real.mul_iSup_of_nonneg hr]
  congr 1
  funext q
  rw [← abs_of_nonneg hr, ← abs_mul, Finset.mul_sum, abs_of_nonneg hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change q.val i * (r * x i) = r * (q.val i * x i)
  ring

private lemma constant_sum (n : ℕ) (μ : ℝ) : singularSum (center n μ) = n * |μ| := by
  apply le_antisymm
  · apply (sublevel _ _).mpr
    intro q
    change |∑ i, q.val i * μ| ≤ _
    rw [← Finset.sum_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have h := q.property.2 (fun _ => 1) (fun _ => 1)
    simp at h
    linarith
  · refine le_trans ?_ (le_ciSup (bounded (center n μ)) (⟨_, diagonal n⟩ : contractions n))
    simp [center, Fintype.sum_prod_type, ite_mul, abs_mul]

private lemma polar [NeZero n] (f : E n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ u : sphere (0 : E n) 1,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n*n-1)) * f (r • u.val)
        ∂volume ∂(volume : Measure (E n)).toSphere := by
  let g := fun p : sphere (0 : E n) 1 × Ioi (0 : ℝ) => f (p.2.val • p.1.val)
  have hg : Measurable g := hf.comp (by fun_prop)
  have hp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) g
  have he : (fun x => g (homeomorphUnitSphereProd (E n) x)) =
      (fun x : ({0}ᶜ : Set (E n)) => f x.val) := by
    funext x
    have h := congrArg Subtype.val ((homeomorphUnitSphereProd (E n)).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h
    exact congrArg f h
  rw [he, lintegral_subtype_comap (measurableSet_singleton _).compl f,
    restrict_compl_singleton, lintegral_prod g hg.aemeasurable] at hp
  rw [hp]
  apply lintegral_congr
  intro u
  have hd : Module.finrank ℝ (E n) = n*n := by simp [E]
  have hgu : Measurable (fun y : Ioi (0 : ℝ) => g (u, y)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [hd, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hgu]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (n*n-1)) * f (r • u.val))

end OMA.S_mo_146193_c2

open OMA.S_mo_146193_c2

theorem OMA.solution : type_of% @OMA.S_mo_146193_c2.main := by
  intro n hn μ v t
  have hs : MeasurableSet ((@singularSum n) ⁻¹' Iic t) := (measurable_sum n) measurableSet_Iic
  rw [Measure.map_apply (measurable_sum n) measurableSet_Iic]
  unfold law cdf
  split
  · simp [Measure.dirac_apply, Set.indicator, constant_sum]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hd : Measurable (@density n μ v) := by unfold density; fun_prop
  rw [polar _ (hd.indicator hs)]
  apply lintegral_congr
  intro u
  have hu : ‖u.val‖ = 1 := by simp
  unfold radial
  rw [← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
    ← lintegral_indicator measurableSet_Iic]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have he : r • u.val ∈ (@singularSum n) ⁻¹' Iic t ↔ r ∈ Iic (t / singularSum u.val) := by
    rw [mem_preimage, mem_Iic, mem_Iic, scale _ hr'.le, le_div_iff₀ (positive u)]
  dsimp only
  by_cases h : r ∈ Iic (t / singularSum u.val)
  · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
    simp only [density, normalizer, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr', hu, mul_one, real_inner_smul_left]
  · rw [indicator_of_notMem (mt he.mp h), indicator_of_notMem h, mul_zero]
