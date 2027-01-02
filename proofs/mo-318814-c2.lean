import OMAStatements.S_mo_318814_c2

namespace OMA.S_mo_318814_c2_proof

open OMA.S_mo_318814_c2 MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

abbrev Ω : Type u := ULift.{u} Bool

instance : MeasurableSpace Ω.{u} := ⊤

noncomputable def μ : Measure Ω.{u} :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ⟨true⟩ + Measure.dirac ⟨false⟩)

instance : IsProbabilityMeasure μ.{u} := by
  constructor
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← mul_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  simp [μ, Measure.smul_apply, Measure.add_apply, hhalf]

noncomputable def F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω.{u}) :=
  Filtration.const ℝ≥0 ⊥ bot_le

noncomputable def H : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω.{u}) :=
  Filtration.const ℝ≥0 ⊤ le_rfl

def X : ℝ≥0 → Ω.{u} → ℝ := fun _ ω => if ω.down then 1 else -1
def Y : ℝ≥0 → Ω.{u} → ℝ := fun _ ω => if ω.down then -1 else 1

lemma μ_eq_zero_iff (N : Set Ω.{u}) : μ N = 0 ↔ N = ∅ := by
  constructor
  · intro hN
    ext ⟨b⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have hpos : 0 < μ ({⟨b⟩} : Set Ω.{u}) := by
      cases b <;> simp [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply]
    have hle : μ ({⟨b⟩} : Set Ω.{u}) ≤ μ N :=
      measure_mono (Set.singleton_subset_iff.mpr hb)
    rw [hN] at hle
    exact (not_lt_of_ge hle) hpos
  · rintro rfl
    simp

lemma integral_μ (f : Ω.{u} → ℝ) : ∫ ω, f ω ∂μ = (f ⟨true⟩ + f ⟨false⟩) / 2 := by
  have hi1 : Integrable f (Measure.dirac (⟨true⟩ : Ω.{u})) := integrable_dirac (by simp)
  have hi2 : Integrable f (Measure.dirac (⟨false⟩ : Ω.{u})) := integrable_dirac (by simp)
  rw [μ, integral_smul_measure, integral_add_measure hi1 hi2, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma integrable_μ (f : Ω.{u} → ℝ) : Integrable f μ := by
  have hi1 : Integrable f (Measure.dirac (⟨true⟩ : Ω.{u})) := integrable_dirac (by simp)
  have hi2 : Integrable f (Measure.dirac (⟨false⟩ : Ω.{u})) := integrable_dirac (by simp)
  exact (integrable_add_measure.mpr ⟨hi1, hi2⟩).smul_measure (by simp)

lemma moments_const (Z : ℝ≥0 → Ω.{u} → ℝ) (hZ : ∀ t ω, Z t ω = Z 0 ω) :
    momentsExist μ Z := by
  intro s T _ k
  constructor
  · refine Filter.Eventually.of_forall fun ω => ?_
    have hconst : (fun t : ℝ => (Z (Real.toNNReal t) ω) ^ k) = fun _ => (Z 0 ω) ^ k := by
      funext t; rw [hZ]
    rw [hconst]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · exact integrable_μ _

lemma integral_powerIntegral_eq (s T : ℝ≥0) (k : ℕ) :
    ∫ ω, powerIntegral Y s T k ω ∂μ = ∫ ω, powerIntegral X s T k ω ∂μ := by
  rw [integral_μ, integral_μ]
  simp only [powerIntegral, X, Y, Bool.false_eq_true, ite_true, ite_false, one_pow]
  ring

end OMA.S_mo_318814_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814_c2.main) := by
  intro h
  open OMA.S_mo_318814_c2 OMA.S_mo_318814_c2_proof MeasureTheory ProbabilityTheory in
  have hF_le_H : F ≤ H := fun _ => bot_le
  have hF_rc : F.IsRightContinuous := ⟨fun i => by
    simp only [F, Filtration.rightCont, Filtration.const_apply]
    split_ifs
    · exact iInf₂_le (i + 1) (lt_add_one i)
    · exact le_rfl⟩
  have hF_comp : ∀ (t : NNReal) (N : Set Ω), μ N = 0 → MeasurableSet[F t] N := by
    intro t N hN
    rw [(μ_eq_zero_iff N).mp hN]
    exact @MeasurableSet.empty _ (F t)
  have hAX : Adapted H X := fun _ _ _ => trivial
  have hAY : Adapted H Y := fun _ _ _ => trivial
  have hCX : ∀ ω, Continuous (fun t => X t ω) := fun _ => continuous_const
  have hCY : ∀ ω, Continuous (fun t => Y t ω) := fun _ => continuous_const
  have hMX : momentsExist μ X := moments_const X (fun _ _ => rfl)
  have hMY : momentsExist μ Y := moments_const Y (fun _ _ => rfl)
  have hcond : ∀ (s T : NNReal), s ≤ T → ∀ k : ℕ,
      μ[powerIntegral Y s T k | F s] =ᵐ[μ] μ[powerIntegral X s T k | F s] := by
    intro s T _ k
    change μ[powerIntegral Y s T k | ⊥] =ᵐ[μ] μ[powerIntegral X s T k | ⊥]
    have : NeZero μ := ⟨fun h0 => by have := measure_univ (μ := μ); rw [h0] at this; simp at this⟩
    rw [condExp_bot' (μ := μ), condExp_bot' (μ := μ), integral_powerIntegral_eq s T k]
  have hae := h Ω μ F H X Y hF_le_H hF_rc hF_comp hAX hAY hCX hCY hMX hMY hcond 0
  rw [Filter.EventuallyEq, ae_iff] at hae
  have hset : {ω : Ω | ¬ X 0 ω = Y 0 ω} = Set.univ := by
    ext ⟨b⟩
    cases b <;> simp [X, Y] <;> norm_num
  rw [hset] at hae
  have h1 := (μ_eq_zero_iff Set.univ).mp hae
  have : (⟨true⟩ : Ω) ∈ (∅ : Set Ω) := h1 ▸ Set.mem_univ _
  exact this
