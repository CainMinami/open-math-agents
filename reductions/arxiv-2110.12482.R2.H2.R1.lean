import OMAReductions.R_arxiv_2110_12482_R2

-- Reduction arxiv-2110.12482.R2.H2.R1 of step arxiv-2110.12482.R2.H2
-- Credit: @TheBeems

namespace OMA.R_arxiv_2110_12482_R2_H2_R1

open OMA.S_arxiv_2110_12482 MeasureTheory
open scoped BigOperators ENNReal

/-- On each output ball estimate inputs bounded by the radius. The constant
is chosen before the radius and before the inputs. -/
def H1 : Prop :=
  ∀ (d k : ℕ), d % 2 ≠ 0 → 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (g : Fin k → Point d → ℂ),
          (∀ j, MemLp (g j) p (volume.restrict (U j))) →
          (∀ j ξ, ‖g j ξ‖ ≤ (n : ℝ)) →
          eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k)
            (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) ≤
          C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

/-- The global norm is bounded by the supremum along a single sequence.
At radius `n` the inputs are truncated at height `n`, using strongly
measurable representatives. The statement includes the infinite exponents. -/
def H2 : Prop :=
  ∀ (d k : ℕ), 0 < k → ∀ (U : Fin k → Set (Point d)),
    (∀ j, IsCompact (U j)) → ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q →
      ∀ (g : Fin k → Point d → ℂ)
        (hg : ∀ j, MemLp (g j) p (volume.restrict (U j))),
        let f := fun j => (hg j).aestronglyMeasurable.mk (g j)
        let cut := fun (n : ℕ) j => {ξ | ‖f j ξ‖ ≤ (n : ℝ)}.indicator (f j)
        eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) (q / k) volume ≤
          ⨆ n : ℕ, eLpNorm (fun x => ∏ j, extendCap (U j) (cut n j) x) (q / k)
            (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ)))

theorem main : H1 → H2 → OMA.R_arxiv_2110_12482_R2.H2 := by
  classical
  intro h₁ h₂ d k hd hk hkd U hU hT p q hp hq hr
  obtain ⟨C, hC, bound⟩ := h₁ d k hd hk hkd U hU hT p q hp hq hr
  refine ⟨C, hC, ?_⟩
  intro g hg
  let f := fun j => (hg j).aestronglyMeasurable.mk (g j)
  let cut := fun (n : ℕ) j => {ξ | ‖f j ξ‖ ≤ (n : ℝ)}.indicator (f j)
  have hf (j : Fin k) : StronglyMeasurable (f j) :=
    (hg j).aestronglyMeasurable.stronglyMeasurable_mk
  have heq (j : Fin k) : g j =ᵐ[volume.restrict (U j)] f j :=
    (hg j).aestronglyMeasurable.ae_eq_mk
  have hset (n : ℕ) (j : Fin k) : MeasurableSet {ξ | ‖f j ξ‖ ≤ (n : ℝ)} :=
    measurableSet_le (hf j).measurable.norm measurable_const
  have small (n : ℕ) (j : Fin k) (ξ : Point d) : ‖cut n j ξ‖ ≤ (n : ℝ) := by
    unfold cut
    by_cases h : ‖f j ξ‖ ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (show ξ ∈ {η | ‖f j η‖ ≤ (n : ℝ)} from h)]
      exact h
    · rw [Set.indicator_of_notMem (show ξ ∉ {η | ‖f j η‖ ≤ (n : ℝ)} from h)]
      simp
  have normCut (n : ℕ) (j : Fin k) :
      eLpNorm (cut n j) p (volume.restrict (U j)) ≤
        eLpNorm (g j) p (volume.restrict (U j)) := by
    apply eLpNorm_mono_ae <;> try exact ((hf j).indicator (hset n j)).aestronglyMeasurable
    filter_upwards [heq j] with ξ hξ
    rw [hξ]
    unfold cut
    by_cases h : ‖f j ξ‖ ≤ (n : ℝ)
    · simp only [Set.indicator_of_mem (show ξ ∈ {η | ‖f j η‖ ≤ (n : ℝ)} from h), le_refl]
    · rw [Set.indicator_of_notMem (show ξ ∉ {η | ‖f j η‖ ≤ (n : ℝ)} from h)]
      simp
  have memCut (n : ℕ) (j : Fin k) : MemLp (cut n j) p (volume.restrict (U j)) := by
    exact ⟨((hf j).indicator (hset n j)).aestronglyMeasurable,
      (normCut n j).trans_lt (hg j).2⟩
  refine (h₂ d k (by omega) U (fun j => (hU j).1) p q hp hq g hg).trans ?_
  refine iSup_le fun n => ?_
  refine (bound n (cut n) (memCut n) (small n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ C from bot_le)
  first
  | exact Finset.prod_le_prod fun j _ => normCut n j
  | exact Finset.prod_le_prod' fun j _ => normCut n j

end OMA.R_arxiv_2110_12482_R2_H2_R1
