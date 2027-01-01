import OMAStatements.S_mo_401631_c2
import Mathlib

namespace W2_401631

open OMA.S_mo_401631_c2 Filter Topology

lemma vol_pos_eq (b σ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (h : 0 < b p) :
    vol b σ p = σ p / 2 := by
  unfold vol; rw [if_pos h]; norm_num

lemma vol_nonpos_eq (b σ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (h : ¬ 0 < b p) :
    vol b σ p = σ p := by
  unfold vol; rw [if_neg h]; norm_num

lemma vol_measurable (b σ : ℝ × ℝ × ℝ → ℝ) (hb : Continuous b) (hσ : Continuous σ) :
    Measurable (vol b σ) := by
  have hset : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < b p} :=
    (isOpen_lt continuous_const hb).measurableSet
  have hite : Measurable (fun p : ℝ × ℝ × ℝ => if 0 < b p then (1 : ℝ) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  unfold vol
  exact hσ.measurable.div (measurable_const.add hite)

lemma vol_bounds (b σ : ℝ × ℝ × ℝ → ℝ) (s₀ : ℝ) (hs : 0 < s₀) (p : ℝ × ℝ × ℝ)
    (hp : s₀ ≤ σ p) : s₀ / 2 ≤ vol b σ p ∧ vol b σ p ≤ σ p := by
  by_cases h : 0 < b p
  · rw [vol_pos_eq b σ p h]; constructor <;> linarith
  · rw [vol_nonpos_eq b σ p h]; constructor <;> linarith

lemma vol_contAt (b σ : ℝ × ℝ × ℝ → ℝ) (hb : Continuous b) (hσ : Continuous σ)
    (p : ℝ × ℝ × ℝ) (hp : b p ≠ 0) : ContinuousAt (vol b σ) p := by
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hev : ∀ᶠ q in 𝓝 p, b q < 0 := hb.continuousAt.eventually (gt_mem_nhds hneg)
    have heq : (fun q => σ q) =ᶠ[𝓝 p] vol b σ := by
      filter_upwards [hev] with q hq
      exact (vol_nonpos_eq b σ q (by linarith)).symm
    exact hσ.continuousAt.congr heq
  · have hev : ∀ᶠ q in 𝓝 p, 0 < b q := hb.continuousAt.eventually (lt_mem_nhds hpos)
    have heq : (fun q => σ q / 2) =ᶠ[𝓝 p] vol b σ := by
      filter_upwards [hev] with q hq
      exact (vol_pos_eq b σ q hq).symm
    exact (hσ.continuousAt.div_const 2).congr heq

end W2_401631

open W2_401631 in
theorem OMA.solution : type_of% @OMA.S_mo_401631_c2.main := by
  intro b σ s₀ S hb hσ hs hbd
  refine ⟨vol_measurable b σ hb hσ, fun p => ?_, fun p hp => vol_contAt b σ hb hσ p hp⟩
  obtain ⟨h1, h2⟩ := vol_bounds b σ s₀ hs p (hbd p).1
  exact ⟨h1, h2, h2.trans (hbd p).2⟩
