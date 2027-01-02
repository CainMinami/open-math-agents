-- corrects: mo-451689
import Mathlib

/-!
Fundamental groups between surjective proper fibrations, https://mathoverflow.net/questions/451689
Credit: @pankajarm

`main` is the topological form of the question, with answer yes and index `1`. Let `f : X → Y` be a proper
continuous map whose fibres are all connected (so nonempty, hence `f` is surjective), let `X` be locally
path-connected, and let `Y` have a simply connected covering space `p : E → Y`. Then `π₁(X, x) → π₁(Y, f x)` is
surjective at every base point `x`; in particular its image has finite index. No irreducibility or normality enters.
The idea (pull back a covering of `Y` and use that closed maps with connected fibres and connected base have
connected source) is from the comments on the question.
Complex varieties are not formalized: that the analytic topology of a quasi-projective variety is locally
path-connected and has a universal covering, and that proper morphisms give proper maps with the same connected
fibres, are classical facts used only when `main` is applied to the question.
-/

namespace OMA.S_mo_451689_c2

theorem main : ∀ (X Y E : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace E] (p : E → Y),
    IsCoveringMap p → Function.Surjective p →
    ∀ f : C(X, Y), IsProperMap f → (∀ y : Y, IsConnected (f ⁻¹' {y})) →
    ∀ x : X, Function.Surjective (FundamentalGroup.map f x) ∧
      (FundamentalGroup.map f x).range.FiniteIndex := by sorry

end OMA.S_mo_451689_c2
