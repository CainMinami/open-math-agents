import OMAReductions.R_mo_434611_R4

-- Credit: @thatoneguy006
-- Source: https://mathoverflow.net/questions/434611
-- Credit: @JohnnyHBomb (Astra), emptyAttains in R2, adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b573a97eec18be77252b68305b87230bbcada0/reductions/mo-434611.R2.lean#L202-L212

namespace OMA.R_mo_434611_R4_H2_R1

open OMA.S_mo_434611 UniformSpace

/-- Extract a packing at one fixed positive scale. -/
def H1 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], CompactSpace Y ∨
    ∃ (δ : ℝ) (u : ℕ → Y), 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ dist (u i) (u j)

/-- Restrict an embedding to the dense copy of the test space. -/
def H2 : Prop :=
  ∀ (Y Z : Type) [MetricSpace Y] [MetricSpace Z]
    (e : CommonEmbedding Y (Completion Z)),
    ∃ f : CommonEmbedding Y Z, separation f = separation e

/-- Extend the right-hand isometry after completing the common ambient space. -/
def H3 : Prop :=
  ∀ (Y Z : Type) [MetricSpace Y] [MetricSpace Z]
    (f : CommonEmbedding Y Z),
    ∃ e : CommonEmbedding Y (Completion Z), separation e = separation f

/-- Geometric obstruction. The test space may now be incomplete. -/
def H4 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] (δ : ℝ) (u : ℕ → Y),
    0 < δ → (∀ i j, i ≠ j → δ ≤ dist (u i) (u j)) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : Nonempty Z), ¬ AchievesDistance Y Z

lemma empty_test (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] [Nonempty Z] :
    AchievesDistance X Z := by
  let e : CommonEmbedding X Z :=
    ⟨Z, inferInstance, isEmptyElim, id, Isometry.of_dist_eq (fun x _ => isEmptyElim x), isometry_id⟩
  refine ⟨e, fun b => ?_⟩
  letI := b.metric
  have ht : separation b = ⊤ := by
    change Metric.hausdorffEDist (Set.range b.left) (Set.range b.right) = ⊤
    rw [Metric.hausdorffEDist_comm, Set.range_eq_empty b.left,
      Metric.hausdorffEDist_empty (Set.range_nonempty _)]
  rw [ht]
  exact le_top

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_434611_R4.H2 := by
  intro pack restrictTest extendTest obstruction X Y mx my cx cy hx _ transfer
  letI : IsEmpty X := ⟨fun x => hx ⟨x⟩⟩
  rcases pack Y with compact | ⟨δ, u, pos, apart⟩
  · exact compact
  obtain ⟨Z, mz, nz, bad⟩ := obstruction Y δ u pos apart
  letI : Nonempty (Completion Z) := ⟨↑(Classical.choice nz)⟩
  obtain ⟨e, minimal⟩ := transfer (Completion Z) (empty_test X (Completion Z))
  obtain ⟨f, hf⟩ := restrictTest Y Z e
  apply False.elim
  apply bad
  refine ⟨f, fun g => ?_⟩
  obtain ⟨h, hh⟩ := extendTest Y Z g
  exact hf.le.trans ((minimal h).trans hh.le)

end OMA.R_mo_434611_R4_H2_R1
