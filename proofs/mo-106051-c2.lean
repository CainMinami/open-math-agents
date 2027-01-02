import OMAStatements.S_mo_106051_c2
import Mathlib

namespace MO106051C2

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma half_at_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v (Set.Iic μ) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := μ) hv
  set m := gaussianReal μ v with hm
  have hsymm : m (Set.Iic μ) = m (Set.Ici μ) := by
    have h1 : m.map (fun x => 2 * μ - x) = m := by
      rw [hm, gaussianReal_map_const_sub]; congr 1; ring
    conv_lhs => rw [← h1]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;> intro h <;> linarith
  have hIoi : m (Set.Ioi μ) = m (Set.Ici μ) := measure_congr Ioi_ae_eq_Ici
  have hsum : m (Set.Iic μ) + m (Set.Ioi μ) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at hx hx'; linarith) measurableSet_Ioi,
      Set.Iic_union_Ioi, measure_univ]
  rw [hIoi, ← hsymm] at hsum
  have hne : m (Set.Iic μ) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.add_halves 1] at hsum
  have : m (Set.Iic μ) * 2 = 1 / 2 * 2 := by
    rw [mul_two, mul_two]; simpa using hsum
  exact (ENNReal.mul_left_inj (by norm_num) (by norm_num)).mp this

end MO106051C2

open MeasureTheory ProbabilityTheory MO106051C2 in
theorem OMA.solution : type_of% @OMA.S_mo_106051_c2.main := by
  intro N Ω _ P _ μ v X hX hind
  have hall : ∀ c : ℝ, P {ω | ∀ i, X i ω ≤ c} = ∏ i, gaussianReal μ (v i) (Set.Iic c) := by
    intro c
    have hset : {ω | ∀ i, X i ω ≤ c} = ⋂ i ∈ (Finset.univ : Finset (Fin N)), X i ⁻¹' Set.Iic c := by
      ext ω; simp
    rw [hset, hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Iic)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hX i).measure_eq (p := fun x => x ≤ c) measurableSet_Iic
  have hex : ∀ c : ℝ, P {ω | ∃ i, c < X i ω} = 1 - ∏ i, gaussianReal μ (v i) (Set.Iic c) := by
    intro c
    have hnm : NullMeasurableSet {ω | ∀ i, X i ω ≤ c} P := by
      have : {ω | ∀ i, X i ω ≤ c} = ⋂ i, X i ⁻¹' Set.Iic c := by ext ω; simp
      rw [this]
      exact NullMeasurableSet.iInter fun i => (hX i).aemeasurable.nullMeasurable measurableSet_Iic
    have hc : {ω | ∃ i, c < X i ω} = {ω | ∀ i, X i ω ≤ c}ᶜ := by
      ext ω; simp
    rw [hc, prob_compl_eq_one_sub₀ hnm, hall c]
  refine ⟨hall, hex, fun hv => ?_⟩
  rw [hex μ]
  congr 1
  rw [Finset.prod_congr rfl (fun i _ => half_at_mean μ (hv i))]
  simp
