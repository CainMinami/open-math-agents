import OMAReductions.R_mo_409692_R1

-- Step mo-409692.R1.H2: hypothesis H2 of reduction mo-409692.R1
-- Credit: @thatoneguy006
-- H2 := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y] [CompactSpace X] [CompactSpace Y] [ChartedSpace (Eucl 4) X] [ChartedSpace (Eucl 3) Y] [IsManifold (euclideanModel 4) ∞ X] [IsManifold (euclideanModel 3) ∞ Y], ¬ Nonempty X → Orientable 4 X → Orientable 3 Y →     ∀ (e : Y → X), IsSmoothEmbedding (euclideanModel 3) (euclideanModel 4) ∞ e →     ∀ f : Diff4 X, f '' Set.range e = Set.range e →       TopologicallyIsotopic f.toHomeomorph (Homeomorph.refl X) →       ∃ g : Diff4 X, SmoothlyIsotopic f g ∧ ∀ y : Y, g (e y) = e y

theorem OMA.solution : OMA.R_mo_409692_R1.H2 := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ hX _ _ e _ f _ _
  -- Keep f constant in time. Both space-time maps have empty domain.
  refine ⟨f, ⟨fun _ => f, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro z
    exact (hX ⟨z.2⟩).elim
  · intro z
    exact (hX ⟨z.2⟩).elim
  · intro y
    exact (hX ⟨e y⟩).elim
