import OMAStatements.S_arxiv_2609_32914_c2
import Mathlib

/-
Route: a set of Hausdorff dimension below n is Lebesgue-null in Fin n to R (Mathlib's
hausdorffMeasure_of_dimH_lt and hausdorffMeasure_pi_real); a null measurable hull of the support
set separates an absolutely continuous law from the target. A set of dimension below n has empty
interior, so its complement is a nonempty open set, charged by a law of full support.
-/

namespace L3KC32914

open MeasureTheory OMA.S_arxiv_2609_32914_c2

theorem vol_null {n : ℕ} (S : Set (Fin n → ℝ)) (h : dimH S < n) :
    (volume : Measure (Fin n → ℝ)) S = 0 := by
  have h1 : dimH S < ((n : NNReal) : ENNReal) := by simpa using h
  have h2 := hausdorffMeasure_of_dimH_lt (X := Fin n → ℝ) h1
  rw [← hausdorffMeasure_pi_real]
  simpa [Fintype.card_fin] using h2

theorem interior_empty {n : ℕ} (S : Set (Fin n → ℝ)) (h : dimH S < n) :
    ¬ (interior S).Nonempty := by
  intro hne
  have := Real.dimH_of_nonempty_interior hne
  rw [Module.finrank_fin_fun] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem part1 (n : ℕ) (μ ν : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ volume)
    (hdim : dimH S < n) (hν : ν Sᶜ = 0) :
    (∃ A, MeasurableSet A ∧ μ A = 0 ∧ ν A = 1) ∧ tvDist μ ν = 1 ∧ μ ≠ ν := by
  have hS := vol_null S hdim
  set A := toMeasurable (volume : Measure (Fin n → ℝ)) S with hAdef
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hvolA : (volume : Measure (Fin n → ℝ)) A = 0 := by
    rw [hAdef, measure_toMeasurable]; exact hS
  have hμA : μ A = 0 := hac hvolA
  have hνAc : ν Aᶜ = 0 := by
    refine measure_mono_null ?_ hν
    exact Set.compl_subset_compl.mpr (subset_toMeasurable _ _)
  have hνA : ν A = 1 := (prob_compl_eq_zero_iff hAm).mp hνAc
  refine ⟨⟨A, hAm, hμA, hνA⟩, ?_, ?_⟩
  · have hbdd : ∀ B : {B : Set (Fin n → ℝ) // MeasurableSet B},
        |μ.real B.1 - ν.real B.1| ≤ 1 := by
      intro B
      have h1 : μ.real B.1 ≤ 1 := measureReal_le_one
      have h2 : ν.real B.1 ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ μ.real B.1 := measureReal_nonneg
      have h4 : 0 ≤ ν.real B.1 := measureReal_nonneg
      rw [abs_le]; constructor <;> linarith
    have hval : |μ.real A - ν.real A| = 1 := by
      simp [Measure.real, hμA, hνA]
    apply le_antisymm
    · haveI : Nonempty {B : Set (Fin n → ℝ) // MeasurableSet B} := ⟨⟨∅, MeasurableSet.empty⟩⟩
      exact ciSup_le hbdd
    · have hb : BddAbove (Set.range fun B : {B : Set (Fin n → ℝ) // MeasurableSet B} =>
          |μ.real B.1 - ν.real B.1|) := ⟨1, by rintro _ ⟨B, rfl⟩; exact hbdd B⟩
      have := le_ciSup hb ⟨A, hAm⟩
      rw [hval] at this
      exact this
  · intro heq
    rw [heq] at hμA
    rw [hμA] at hνA
    exact zero_ne_one hνA

theorem part2 (n : ℕ) (μ ν : Measure (Fin n → ℝ)) (S : Set (Fin n → ℝ))
    (hfull : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → 0 < μ U)
    (hcl : IsClosed S) (hdim : dimH S < n) (hν : ν Sᶜ = 0) : 0 < μ Sᶜ ∧ μ ≠ ν := by
  have hne : Sᶜ.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hc
    apply interior_empty S hdim
    rw [hc, interior_univ]
    exact Set.univ_nonempty
  have hpos := hfull Sᶜ hcl.isOpen_compl hne
  refine ⟨hpos, ?_⟩
  intro heq
  rw [heq, hν] at hpos
  exact lt_irrefl _ hpos

theorem part3 (k n : ℕ) (φ : (Fin k → ℝ) → (Fin n → ℝ)) (hφ : ContDiff ℝ 1 φ) (hk : k < n) :
    dimH (Set.range φ) < n := by
  have h := hφ.dimH_range_le
  rw [Module.finrank_fin_fun] at h
  exact lt_of_le_of_lt h (by exact_mod_cast hk)

end L3KC32914

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32914_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n Θ μ ν S hμ hν hac θ hdim hS
    have := hμ θ
    have := hν θ
    exact L3KC32914.part1 n (μ θ) (ν θ) (S θ) (hac θ) hdim hS
  · intro n μ ν S hfull hcl hdim hS
    exact L3KC32914.part2 n μ ν S hfull hcl hdim hS
  · intro k n φ hφ hk
    exact L3KC32914.part3 k n φ hφ hk
