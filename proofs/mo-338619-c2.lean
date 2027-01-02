import OMAStatements.S_mo_338619_c2

/-!
The proposal sees two bits. On the target only the first bit is observable.
Every point has positive outer measure. For every feasible mixture, the
inner integrand from (false,false) distinguishes (true,false) from
(true,true), which no measurable representative can do.
-/

open MeasureTheory OMA.S_mo_338619_c2
open scoped ENNReal NNReal

namespace OMA.MO338619Example
noncomputable section

structure State where
  first : Bool
  second : Bool

instance : MeasurableSpace State :=
  MeasurableSpace.comap State.first inferInstance

def move : (Bool × Bool) ≃ State where
  toFun z := ⟨z.1, z.2⟩
  invFun x := (x.first, x.second)
  left_inv _ := rfl
  right_inv _ := rfl

def law : Measure (Bool × Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count

def model : Data State (Bool × Bool) Bool where
  base := law.map move
  source := law
  f x := if x.first then 2 else 1
  φ _ := move
  p _ := 1
  q _ _ := 1
  proposal z := if z.2.2.2 then 1 else 0

lemma normLaw : law Set.univ = 1 := by
  have h : (∫⁻ _ : Bool × Bool, (1 : ℝ≥0∞) ∂law) = 1 := by
    rw [law, lintegral_smul_measure, lintegral_count, tsum_fintype,
      Fintype.sum_prod_type, smul_eq_mul]
    norm_num [Fintype.sum_bool, ENNReal.inv_mul_cancel]
  simpa only [lintegral_const, one_mul] using h

lemma normBase : model.base Set.univ = 1 := by
  change law.map move Set.univ = 1
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ, normLaw]

lemma normRows (i : Bool) (x : Bool × Bool) :
    (∑ j, ∫⁻ y, (model.proposal ((i,x),(j,y)) : ℝ≥0∞) ∂model.source) = 1 := by
  simp only [model, law, lintegral_smul_measure, lintegral_count, tsum_fintype,
    Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, if_true, Bool.false_eq_true,
    if_false, ENNReal.coe_one, ENNReal.coe_zero, add_zero]
  rw [← mul_add]
  norm_num [ENNReal.inv_mul_cancel]

lemma dataOK : Assumptions model where
  square := by
    let : IsFiniteMeasure model.base := ⟨by rw [normBase]; exact ENNReal.one_lt_top⟩
    have hf : Measurable State.first := Measurable.of_comap_le le_rfl
    have hm : Measurable model.f :=
      (measurable_of_finite (fun b : Bool => if b then (2 : ℝ) else 1)).comp hf
    apply MemLp.of_bound hm.aestronglyMeasurable 2
    apply ae_of_all
    intro x
    change ‖(if x.first then (2 : ℝ) else 1)‖ ≤ 2
    split <;> norm_num
  forward _ := measurable_of_finite _
  transport _ := by simp [model, withDensity_const]
  mp := measurable_const
  mq _ := measurable_const
  massP := by
    change (∫⁻ _ : State, ((1 : ℝ≥0) : ℝ≥0∞) ∂model.base) = 1
    simp [normBase]
  massQ _ := by
    change (∫⁻ _ : State, ((1 : ℝ≥0) : ℝ≥0∞) ∂model.base) = 1
    simp [normBase]
  kernel := measurable_of_finite _
  rows := normRows
  support _ := by simp [model]

lemma chooseChannel (b : Bool) :
    Feasible model (fun i _ => if i = b then 1 else 0) where
  meas _ := measurable_const
  bound _ _ := by split <;> simp
  zero _ _ := by simp [model]
  total _ _ := by simp

lemma everywhere {P : State → Prop} (h : ∀ᵐ x ∂model.base, P x) (x : State) : P x := by
  change ∀ᵐ x ∂law.map move, P x at h
  have hp := ae_of_ae_map (measurable_of_finite move).aemeasurable h
  rw [law, Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_count_iff] at hp
  exact hp (x.first, x.second)

lemma cannotSeparate {g : State → ℝ≥0∞} (h : AEMeasurable g model.base) :
    g ⟨true, false⟩ = g ⟨true, true⟩ := by
  have he : ∀ x, g x = h.mk g x := everywhere h.ae_eq_mk
  have hm := h.measurable_mk (measurableSet_singleton (h.mk g ⟨true, true⟩))
  obtain ⟨s, _, hs⟩ := MeasurableSpace.measurableSet_comap.mp hm
  rw [he, he ⟨true, true⟩]
  change (⟨true, false⟩ : State) ∈ h.mk g ⁻¹' {h.mk g ⟨true, true⟩}
  rw [← hs]
  change (⟨true, true⟩ : State) ∈ State.first ⁻¹' s
  rw [hs]
  exact Set.mem_singleton _

lemma active {w : Bool → State → ℝ≥0} (hw : Feasible model w) (x : State) :
    ∃ i, 0 < w i x := by
  have ht := hw.total x (by simp [model]; split <;> norm_num)
  by_contra! h
  have hz : ∀ i, w i x = 0 := fun i => le_antisymm (h i) zero_le
  simp [hz] at ht

lemma positive {w : Bool → State → ℝ≥0} (hw : Feasible model w) :
    0 < k model w ⟨false, false⟩ ⟨true, true⟩ := by
  obtain ⟨i, hi⟩ := active hw ⟨false, false⟩
  obtain ⟨j, hj⟩ := active hw ⟨true, true⟩
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨j, Finset.mem_univ _, ?_⟩
  simp only [accept, transition, model, move, Equiv.coe_fn_symm_mk, one_mul,
    mul_one, if_true, if_pos hi]
  exact mul_pos (lt_min one_pos (div_pos hj hi)) hi

lemma undefinedForAll {w : Bool → State → ℝ≥0} (hw : Feasible model w) :
    ¬ Defined model w := by
  intro hd
  have hμ : model.μ = model.base := by simp [Data.μ, model, withDensity_const]
  have h := hd.1
  rw [hμ] at h
  have eq := cannotSeparate (everywhere h ⟨false, false⟩)
  have hz : integrand model w ⟨false, false⟩ ⟨true, false⟩ = 0 := by
    simp [integrand, k, transition, model, move]
  have hp : 0 < integrand model w ⟨false, false⟩ ⟨true, true⟩ := by
    have hs : (model.f ⟨false, false⟩ - model.f ⟨true, true⟩) ^ 2 = 1 := by
      norm_num [model]
    rw [integrand, hs, ENNReal.ofReal_one, mul_one]
    exact ENNReal.coe_pos.mpr (positive hw)
  exact hp.ne' (eq.symm.trans hz)

end
end OMA.MO338619Example

open OMA.MO338619Example

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338619_c2.main) := by
  intro h
  obtain ⟨w, hw, hd, _⟩ := h State (Bool × Bool) Bool model dataOK ⟨_, chooseChannel true⟩
  exact undefinedForAll hw hd
