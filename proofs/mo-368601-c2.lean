import OMAStatements.S_mo_368601_c2
import Mathlib

namespace CantorMfd368601

open OMA.S_mo_368601_c2

/-- interleave even and odd coordinates. -/
def sq : Cantor ≃ₜ Cantor × Cantor :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℕ => Bool) Equiv.natSumNatEquivNat).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow

theorem prod_charts (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : CantorCharts X) (hY : CantorCharts Y) : CantorCharts (X × Y) := by
  rintro ⟨a, b⟩
  obtain ⟨U, hU, haU, ⟨e⟩⟩ := hX a
  obtain ⟨V, hV, hbV, ⟨f⟩⟩ := hY b
  refine ⟨U ×ˢ V, hU.prod hV, ⟨haU, hbV⟩, ⟨?_⟩⟩
  exact ((Homeomorph.Set.prod U V).trans (e.prodCongr f)).trans sq.symm

theorem sum_charts (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : CantorCharts X) (hY : CantorCharts Y) : CantorCharts (X ⊕ Y) := by
  rintro (a | b)
  · obtain ⟨U, hU, haU, ⟨e⟩⟩ := hX a
    refine ⟨Sum.inl '' U, ?_, ⟨a, haU, rfl⟩, ⟨?_⟩⟩
    · exact isOpenMap_inl U hU
    · exact (Topology.IsEmbedding.inl.homeomorphImage U).symm.trans e
  · obtain ⟨V, hV, hbV, ⟨f⟩⟩ := hY b
    refine ⟨Sum.inr '' V, ?_, ⟨b, hbV, rfl⟩, ⟨?_⟩⟩
    · exact isOpenMap_inr V hV
    · exact (Topology.IsEmbedding.inr.homeomorphImage V).symm.trans f

end CantorMfd368601

theorem OMA.solution : type_of% @OMA.S_mo_368601_c2.main := by
  refine ⟨⟨CantorMfd368601.sq⟩, ?_⟩
  intro X Y _ _ hX hY
  exact ⟨CantorMfd368601.prod_charts X Y hX hY, CantorMfd368601.sum_charts X Y hX hY⟩
