import OMAStatements.S_arxiv_1807_05741_c2
import Mathlib

namespace WB03A

open MeasureTheory OMA.S_arxiv_1807_05741_c2

lemma meas_sub : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := by fun_prop

lemma prob_of_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {π : Measure (ℝ × ℝ)}
    (h : π ∈ Coupling μ ν) : IsProbabilityMeasure π := by
  constructor
  have h1 : (π.map Prod.fst) Set.univ = μ Set.univ := by rw [h.1]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h1
  simpa using h1

lemma mono (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (p q : ENNReal) (hpq : p ≤ q) :
    W p μ ν ≤ W q μ ν := by
  unfold W
  refine le_iInf₂ fun π hπ => ?_
  have := prob_of_coupling hπ
  refine (iInf₂_le π hπ).trans ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le hpq meas_sub.aestronglyMeasurable

lemma diag (μ : Measure ℝ) (p : ENNReal) : W p μ μ = 0 := by
  refine le_antisymm ?_ bot_le
  have hg : Measurable (fun x : ℝ => (x, x)) := by fun_prop
  have hc : μ.map (fun x : ℝ => (x, x)) ∈ Coupling μ μ := by
    constructor
    · rw [Measure.map_map measurable_fst hg]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hg]; exact Measure.map_id
  refine (iInf₂_le _ hc).trans (le_of_eq ?_)
  rw [eLpNorm_map_measure meas_sub.aestronglyMeasurable hg.aemeasurable]
  have : ((fun z : ℝ × ℝ => z.1 - z.2) ∘ fun x : ℝ => (x, x)) = 0 := by
    funext x; simp
  rw [this, eLpNorm_zero]

lemma symm_le (μ ν : Measure ℝ) (p : ENNReal) : W p μ ν ≤ W p ν μ := by
  unfold W
  refine le_iInf₂ fun π hπ => ?_
  have hs : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ) := measurable_swap
  have hc : π.map Prod.swap ∈ Coupling μ ν := by
    constructor
    · rw [Measure.map_map measurable_fst hs]; exact hπ.2
    · rw [Measure.map_map measurable_snd hs]; exact hπ.1
  refine (iInf₂_le _ hc).trans (le_of_eq ?_)
  rw [eLpNorm_map_measure meas_sub.aestronglyMeasurable hs.aemeasurable]
  have : ((fun z : ℝ × ℝ => z.1 - z.2) ∘ Prod.swap) = -(fun z : ℝ × ℝ => z.1 - z.2) := by
    funext z; simp
  rw [this, eLpNorm_neg]

end WB03A

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741_c2.main := by
  intro μ ν hμ _
  exact ⟨fun p q h => WB03A.mono μ ν p q h, fun p => WB03A.diag μ p,
    fun p => le_antisymm (WB03A.symm_le μ ν p) (WB03A.symm_le ν μ p)⟩
