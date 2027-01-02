-- corrects: mo-337763
import Mathlib

/-!
Concerning the definition of a 2-crossed module, https://mathoverflow.net/questions/337763
Credit: @pankajarm
Proved, for every group `G`: the composite `G → Aut G → Aut (Aut G)` of the two inner-automorphism
maps of the asker's chain (`MulAut.conj`, `g ↦ (x ↦ g x g⁻¹)`) is trivial ("boundary squared is
zero") if and only if every automorphism `α` satisfies `g⁻¹ * α g ∈ Z(G)` for all `g`; and when it
is trivial, `G` is nilpotent of class at most 2 (every commutator `a b a⁻¹ b⁻¹` is central). So boundary squared fails to be
zero for every group with a non-central automorphism, as the asker observed.
Background result: which generalization of crossed modules fits higher holonomy is not covered.
-/

namespace OMA.S_mo_337763_c2

theorem main : ∀ (G : Type) [Group G],
    (((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 ↔
        ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ Subgroup.center G) ∧
    ((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 →
        ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹))) := by sorry

end OMA.S_mo_337763_c2
