-- corrects: mo-225964
import Mathlib

/-! https://mathoverflow.net/questions/225964
The defect image carries a unique group law making the defect a homomorphism
exactly in the normal case. The law need not be inherited from H.
The second assertion realizes the observation of Arturo Magidin in the comments,
using two faithful permutation representations on two copies of G. -/
namespace OMA.S_mo_225964_c2

def defect {G H : Type} [Group G] [Group H] (f g : G →* H) (x : G) :=
  f x * (g x)⁻¹

def ontoDefect {G H : Type} [Group G] [Group H] (f g : G →* H) (x : G) :
    Set.range (defect f g) := ⟨defect f g x, x, rfl⟩

theorem main : ∀ (G : Type) [Group G],
    (∀ (H : Type) [Group H] (f g : G →* H),
      (f.eqLocus g).Normal ↔
        ∃! m : Group (Set.range (defect f g)),
          letI := m
          ∀ x y : G, ontoDefect f g (x * y) = ontoDefect f g x * ontoDefect f g y) ∧
    (∀ K : Subgroup G, ∃ f g : G →* Equiv.Perm (G × Bool),
      Function.Injective f ∧ Function.Injective g ∧ f.eqLocus g = K) := by
  sorry

end OMA.S_mo_225964_c2
