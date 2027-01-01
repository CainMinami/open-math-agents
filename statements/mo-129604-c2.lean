-- corrects: mo-129604
import Mathlib

open Set TopologicalSpace

namespace OMA.S_mo_129604_c2

def IsBernstein (B : Set ℝ) : Prop :=
  ∀ C : Set ℝ, IsClosed C → ¬ C.Countable →
    (C ∩ B).Nonempty ∧ (C ∩ Bᶜ).Nonempty

/-- At points of B a Michael-open set contains a Euclidean neighborhood.
Every point outside B is isolated. -/
def michaelTopology (B : Set ℝ) : TopologicalSpace ℝ where
  IsOpen s := ∀ x ∈ s, x ∈ B → s ∈ nhds x
  isOpen_univ := fun _ _ _ => Filter.univ_mem
  isOpen_inter := fun _ _ hs ht x hx hb => Filter.inter_mem (hs x hx.1 hb) (ht x hx.2 hb)
  isOpen_sUnion := by
    intro S h x hx hb
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    exact Filter.mem_of_superset (h s hs x hxs hb) (subset_sUnion_of_mem hs)

/-- Must every Tychonoff continuous bijective image of a Bernstein Michael line
admit a coarser metrizable topology? -/
theorem main :
    ∀ B : Set ℝ, IsBernstein B →
    ∀ (X : Type) (t : TopologicalSpace X), @T35Space X t →
    ∀ f : ℝ → X, @Continuous ℝ X (michaelTopology B) t f → Function.Bijective f →
    ∃ m : TopologicalSpace X, t ≤ m ∧ @MetrizableSpace X m := by sorry

end OMA.S_mo_129604_c2
