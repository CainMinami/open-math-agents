import OMAStatements.S_mo_314630_c2
import Mathlib

open MeasureTheory

namespace RieszHaar

theorem lc_iff (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜]
    (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    LocallyCompactSpace E ↔ FiniteDimensional 𝕜 E := by
  constructor
  · intro _
    exact FiniteDimensional.of_locallyCompactSpace 𝕜
  · intro _
    have : ProperSpace 𝕜 := ProperSpace.of_locallyCompactSpace 𝕜
    have : ProperSpace E := FiniteDimensional.proper 𝕜 E
    infer_instance

theorem haar (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜]
    (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
    (h : FiniteDimensional 𝕜 E) : ∃ μ : Measure E, μ.IsAddHaarMeasure := by
  have : LocallyCompactSpace E := (lc_iff 𝕜 E).mpr h
  exact ⟨Measure.addHaar, inferInstance⟩

end RieszHaar

theorem OMA.solution : type_of% @OMA.S_mo_314630_c2.main := by
  refine ⟨fun 𝕜 _ _ _ E _ _ => ⟨RieszHaar.lc_iff 𝕜 E, fun h => RieszHaar.haar 𝕜 E h⟩, ?_, ?_⟩
  · intro p _
    infer_instance
  · intro s
    exact completedRiemannZeta_one_sub s
