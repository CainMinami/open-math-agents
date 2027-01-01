import OMAReductions.R_mo_330892_R2

-- Credit: @sashaMSU
-- Basic neighborhoods fix the values on countably many coordinates.
open Set

theorem OMA.solution : OMA.R_mo_330892_R2.H2 := by
  intro I X v hv
  let O (U : Set X) := ∀ x ∈ U, ∃ S : Set I, S.Countable ∧
    ∀ y, EqOn (v x) (v y) S → y ∈ U
  let τ : TopologicalSpace X := {
    IsOpen := O
    isOpen_univ := fun _ _ => ⟨∅, countable_empty, fun _ _ => mem_univ _⟩
    isOpen_inter := by
      intro A B hA hB x hx
      obtain ⟨S,hS,s⟩ := hA x hx.1
      obtain ⟨T,hT,t⟩ := hB x hx.2
      exact ⟨S ∪ T,hS.union hT,fun y h =>
        ⟨s y (h.mono subset_union_left), t y (h.mono subset_union_right)⟩⟩
    isOpen_sUnion := by
      intro A h x hx
      obtain ⟨U,hu,hx⟩ := mem_sUnion.mp hx
      obtain ⟨S,hS,s⟩ := h U hu x hx
      exact ⟨S,hS,fun y hy => mem_sUnion.mpr ⟨U,hu,s y hy⟩⟩
  }
  have cyl (i : I) (b : Bool) : IsOpen {z | v z i = b} := by
    intro x hx
    refine ⟨{i},countable_singleton _,fun y hy => ?_⟩
    exact (hy (mem_singleton i)).symm.trans hx
  have sep : T2Space X := by
    constructor
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hv.ne hxy)
    refine ⟨_,_,cyl i (v x i),cyl i (v y i),rfl,rfl,disjoint_left.mpr ?_⟩
    intro z hz hz'
    exact hi ((show v z i = v x i from hz).symm.trans hz')
  refine ⟨τ,sep,?_,fun _ => Iff.rfl⟩
  intro U hu
  obtain ⟨A,hA,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hu
  intro x hx
  have h (n : ℕ) : ∃ S : Set I, S.Countable ∧ ∀ y, EqOn (v x) (v y) S → y ∈ A n :=
    (show O (A n) from hA n) x (mem_iInter.mp hx n)
  choose S hs he using h
  exact ⟨⋃ n, S n, countable_iUnion hs, fun y hy =>
    mem_iInter.mpr fun n => he n y (hy.mono (subset_iUnion S n))⟩
