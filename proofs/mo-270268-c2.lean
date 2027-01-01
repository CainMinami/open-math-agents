import OMAStatements.S_mo_270268_c2
import Mathlib

namespace P270268
open MeasureTheory Filter

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}

lemma frequently_succ (p : ℕ → Prop) : (∃ᶠ n in atTop, p (n + 1)) ↔ ∃ᶠ n in atTop, p n := by
  rw [frequently_atTop, frequently_atTop]
  constructor
  · intro h a
    obtain ⟨b, hb, h⟩ := h a
    exact ⟨b + 1, by omega, h⟩
  · intro h a
    obtain ⟨b, hb, h⟩ := h (a + 1)
    refine ⟨b - 1, by omega, ?_⟩
    rwa [show b - 1 + 1 = b by omega]

lemma visits (hfull : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) (hc : Continuous T)
    (he : Ergodic T μ) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ U := by
  set L := {x | ∃ᶠ n in atTop, T^[n] x ∈ U} with hL
  have hLm : MeasurableSet L := by
    have : L = ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m ≤ n), T^[n] ⁻¹' U := by
      ext x; simp [hL, frequently_atTop]
    rw [this]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (hc.measurable.iterate n) hU.measurableSet
  have hinv : T ⁻¹' L = L := by
    ext x
    change (∃ᶠ n in atTop, T^[n] (T x) ∈ U) ↔ ∃ᶠ n in atTop, T^[n] x ∈ U
    rw [← frequently_succ (fun n => T^[n] x ∈ U)]
    simp only [Function.iterate_succ_apply]
  rcases he.toPreErgodic.measure_self_or_compl_eq_zero hLm hinv with h | h
  · exfalso
    have h1 := he.toMeasurePreserving.conservative.ae_mem_imp_frequently_image_mem
      hU.measurableSet.nullMeasurableSet
    have h2 : μ U ≤ μ L := measure_mono_ae h1
    have h3 := hfull U hU hne
    rw [h] at h2
    exact absurd (h3.trans_le h2) (lt_irrefl _)
  · exact measure_eq_zero_iff_ae_notMem.1 h |>.mono fun x hx => by
      have : x ∈ L := by simpa using hx
      exact this

end P270268

open MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_270268_c2.main := by
  intro X _ _ _ μ _ T hfull hc he
  refine ⟨fun U hU => ae_all_iff.2 fun k => P270268.visits hfull hc he (U k) (hU k).1 (hU k).2, ?_⟩
  intro _ _
  have hb := TopologicalSpace.isBasis_countableBasis X
  have h1 : ∀ᵐ x ∂μ, ∀ V ∈ TopologicalSpace.countableBasis X, V.Nonempty →
      ∃ᶠ n in atTop, T^[n] x ∈ V := by
    rw [ae_ball_iff (TopologicalSpace.countable_countableBasis X)]
    intro V hV
    by_cases hne : V.Nonempty
    · exact (P270268.visits hfull hc he V (hb.isOpen hV) hne).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hne
  have h2 : ∀ᵐ x ∂μ, Dense (Set.range fun n : ℕ => T^[n] x) := by
    filter_upwards [h1] with x hx
    rw [hb.dense_iff]
    intro V hV hne
    obtain ⟨n, -, hn⟩ := frequently_atTop.1 (hx V hV hne) 0
    exact ⟨_, hn, n, rfl⟩
  refine ⟨h2, ?_⟩
  have hμ : μ ≠ 0 := by
    intro h0
    have := hfull Set.univ isOpen_univ Set.univ_nonempty
    rw [h0] at this
    simp at this
  have := ae_neBot.2 hμ
  exact h2.exists
