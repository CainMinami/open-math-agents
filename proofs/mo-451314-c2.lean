import OMAStatements.S_mo_451314_c2

open Set

namespace OMA.S_mo_451314_c2

private theorem join_iff (L : Type) [CompleteLattice L] :
    (∀ S : Set L, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ↔
    (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a) →
      ∃ a, IsGreatest A a) := by
  classical
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc, he⟩ := h A
    obtain ⟨a, ha, hb⟩ := hA C hC hc
    refine ⟨a, ha, ?_⟩
    intro x hx
    exact (le_sSup hx).trans (he ▸ sSup_le hb : sSup A ≤ a)
  · intro h S
    let A : Set L := {x | ∃ C ⊆ S, C.Countable ∧ sSup C = x}
    have directed : ∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a := by
      intro B hB hc
      have witnesses : ∀ b ∈ B, ∃ C ⊆ S, C.Countable ∧ sSup C = b :=
        fun _ hb => hB hb
      choose! C hs hcount he using witnesses
      let U := ⋃ b ∈ B, C b
      have hU : U ⊆ S := iUnion₂_subset hs
      refine ⟨sSup U, ⟨U, hU, hc.biUnion hcount, rfl⟩, ?_⟩
      intro b hb
      calc
        b = sSup (C b) := (he b hb).symm
        _ ≤ sSup U := sSup_le_sSup (subset_iUnion₂_of_subset b hb (Subset.rfl))
    obtain ⟨a, ⟨C, hs, hc, he⟩, hmax⟩ := h A directed
    refine ⟨C, hs, hc, le_antisymm (sSup_le_sSup hs) ?_⟩
    rw [he]
    apply sSup_le
    intro x hx
    exact hmax (show x ∈ A from
      ⟨{x}, singleton_subset_iff.mpr hx, countable_singleton x, sSup_singleton⟩)

end OMA.S_mo_451314_c2

open OMA.S_mo_451314_c2

theorem OMA.solution : type_of% @OMA.S_mo_451314_c2.main := by
  intro L inst
  rw [forall_and]
  exact and_congr (join_iff L) (join_iff Lᵒᵈ)
