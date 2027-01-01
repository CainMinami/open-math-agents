import OMAReductions.R_mo_330892_R2

-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426311
-- Basic neighborhoods fix the values on countably many coordinates.
open Set

theorem OMA.solution : OMA.R_mo_330892_R2.H2 := by
  intro I X v hv
  let O (U : Set X) := ∀ x ∈ U, ∃ S : Set I, S.Countable ∧
    ∀ y, EqOn (v x) (v y) S → y ∈ U
  letI τ : TopologicalSpace X := {
    IsOpen := O
    isOpen_univ := fun _ _ => ⟨∅, countable_empty, fun _ _ => mem_univ _⟩
    isOpen_inter := by
      intro A B hA hB x hx
      obtain ⟨S, hS, s⟩ := hA x hx.1
      obtain ⟨T, hT, t⟩ := hB x hx.2
      exact ⟨S ∪ T, hS.union hT, fun y h =>
        ⟨s y (h.mono subset_union_left), t y (h.mono subset_union_right)⟩⟩
    isOpen_sUnion := by
      intro A h x hx
      obtain ⟨U, hu, hx⟩ := mem_sUnion.mp hx
      obtain ⟨S, hS, s⟩ := h U hu x hx
      exact ⟨S, hS, fun y hy => mem_sUnion.mpr ⟨U, hu, s y hy⟩⟩
  }
  -- The ordinary product topology is Hausdorff, and each coordinate is continuous.
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  have cont : Continuous v := continuous_pi fun i => continuous_def.mpr fun U _ x hx => by
    refine ⟨{i}, countable_singleton i, fun y e => ?_⟩
    show v y i ∈ U
    rw [← e (mem_singleton i)]
    exact hx
  refine ⟨τ, T2Space.of_injective_continuous hv cont, ?_, fun _ => Iff.rfl⟩
  intro U hu
  obtain ⟨A, hA, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hu
  intro x hx
  have h (n : ℕ) := (show O (A n) from hA n) x (mem_iInter.mp hx n)
  choose S hs he using h
  exact ⟨⋃ n, S n, countable_iUnion hs, fun y hy =>
    mem_iInter.mpr fun n => he n y (hy.mono (subset_iUnion S n))⟩
