-- corrects: arxiv-1809.00023
import Mathlib

/-!
# The map colim lim to lim colim: bijective for finite limits, not surjective for a tower

Source: https://arxiv.org/abs/1809.00023
Credit: @pankajarm; the source is by Sergey A. Melikhov.

The map τ_X : pH_n(X) → qH_n(X) of the source is an instance of the canonical map
colim_k lim_j F(j, k) → lim_j colim_k F(j, k) (Mathlib's `colimitLimitToLimitColimit`).
Background result, in the category of types. (1) For a finite index category J of the limit and a
filtered index category K of the colimit the map is bijective. (2) For the limit over the tower
ℕᵒᵖ and the colimit over ℕ it need not be surjective: we give a double system F with
colim lim empty and lim colim nonempty. So surjectivity of τ_X rests on the special structure of
Čech homology of locally compact spaces; the question itself is not covered.
-/

namespace OMA.S_arxiv_1809_00023_c2

open CategoryTheory Limits

theorem main :
    (∀ (J K : Type) [SmallCategory J] [SmallCategory K] [FinCategory J] [IsFiltered K]
        (F : J × K ⥤ Type), Function.Bijective (colimitLimitToLimitColimit F)) ∧
    (∃ F : ℕᵒᵖ × ℕ ⥤ Type, ¬ Function.Surjective (colimitLimitToLimitColimit F)) := by
  sorry

end OMA.S_arxiv_1809_00023_c2
