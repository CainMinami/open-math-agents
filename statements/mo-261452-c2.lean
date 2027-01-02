-- corrects: mo-261452
import Mathlib

/-!
Group on 2 generators and greedy relations that preserve exponential growth,
https://mathoverflow.net/questions/261452
Credit: @pankajarm
This is a partial answer: it checks the post's heuristic that a further relator can always be
found because a free group on x, y "also contains a free group on three generators xy, xyy, xyyy".
That claim is false: in any group, xyyy = (xyy)(xy)⁻¹(xyy), so the map from the free group on three
letters sending them to xy, xyy, xyyy is never injective. Corrected statement: if x, y generate a
free group of rank 2 then so do xy and xyy (the substitution a ↦ ab, b ↦ abb is an automorphism).
The structure of the direct limit G and whether G has exponential growth are not covered.
-/

namespace OMA.S_mo_261452_c2

theorem main :
    ∀ (G : Type) [Group G] (x y : G),
      (¬ Function.Injective (FreeGroup.lift ![x * y, x * y ^ 2, x * y ^ 3])) ∧
      (Function.Injective (FreeGroup.lift ![x, y]) →
        Function.Injective (FreeGroup.lift ![x * y, x * y ^ 2])) := by
  sorry

end OMA.S_mo_261452_c2
