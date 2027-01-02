import OMAStatements.S_mo_506793_c2
import Mathlib

namespace MO506793C2

/-- A continuous map from a preconnected space to a discrete space is constant. -/
theorem eq_of_continuous {B G : Type} [TopologicalSpace B] [PreconnectedSpace B]
    [TopologicalSpace G] [DiscreteTopology G] {f : B → G} (hf : Continuous f) (x y : B) :
    f x = f y := by
  have hpre : IsPreconnected (Set.range f) := isPreconnected_range hf
  have hsub : (Set.range f).Subsingleton := hpre.subsingleton
  exact hsub ⟨x, rfl⟩ ⟨y, rfl⟩

end MO506793C2

theorem OMA.solution : type_of% @OMA.S_mo_506793_c2.main := by
  intro B G _ _ _ _ _ law x₀
  have hmul : ∀ x, law.mul x = law.mul x₀ := by
    intro x
    funext a b
    have hc : Continuous fun y : B => law.mul y a b := by
      have := law.continuous_mul.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : B => (a, b)))
      simpa [Function.comp_def] using this
    exact MO506793C2.eq_of_continuous hc x x₀
  have hinv : ∀ x, law.inv x = law.inv x₀ := by
    intro x
    funext a
    have hc : Continuous fun y : B => law.inv y a := by
      have := law.continuous_inv.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : B => a))
      simpa [Function.comp_def] using this
    exact MO506793C2.eq_of_continuous hc x x₀
  have hone : ∀ x, law.one x = law.one x₀ :=
    fun x => MO506793C2.eq_of_continuous law.continuous_one x x₀
  refine ⟨fun x => ⟨hmul x, hinv x, hone x⟩,
    fun _ => Equiv.refl G, ?_, ?_, ?_⟩
  · exact continuous_snd
  · exact continuous_snd
  · intro x
    refine ⟨continuous_id, continuous_id, ?_⟩
    intro a b
    simpa using congrFun (congrFun (hmul x) a) b
