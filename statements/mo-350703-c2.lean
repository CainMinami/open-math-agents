-- corrects: mo-350703
import Mathlib

/-!
Self diffeomorphism of S^2 x S^2, https://mathoverflow.net/questions/350703
Credit: @pankajarm

Background result: the words "up to isotopy" in the question cannot be dropped. `main` gives a
smooth self-diffeomorphism of `S² × S²` that is smoothly isotopic to the identity but neither preserves nor
exchanges the two product fibrations: each component of `f(x, y)` really depends on both `x` and `y`
(it turns `x` about the vertical axis by the height of `y`, and `y` by the height of `x`).
Beside it: a diffeomorphism that preserves both fibrations is a product of two diffeomorphisms of `S²`.
The question itself, whether every diffeomorphism is isotopic to one that preserves or exchanges the
fibrations, is described as open in the comments and is not covered.
-/

namespace OMA.S_mo_350703_c2

open scoped Manifold ContDiff

/-- The unit sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Smooth self-diffeomorphisms of `S² × S²`. -/
abbrev Diff : Type := (S2 × S2) ≃ₘ⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2)

/-- `f` maps each fibre of the projection `p` into a fibre of the projection `q`. -/
def MapsFibres (f : S2 × S2 → S2 × S2) (p q : S2 × S2 → S2) : Prop :=
  ∃ g : S2 → S2, ∀ z, q (f z) = g (p z)

/-- `f` is smoothly isotopic to the identity. -/
def IsotopicToId (f : Diff) : Prop :=
  ∃ H : ℝ × (S2 × S2) → S2 × S2,
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ∞ H ∧
    (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = f z) ∧ ∀ t, ∃ h : Diff, ∀ z, H (t, z) = h z

theorem main :
    (∃ f : Diff, IsotopicToId f ∧
      ¬ MapsFibres f Prod.fst Prod.fst ∧ ¬ MapsFibres f Prod.snd Prod.snd ∧
      ¬ MapsFibres f Prod.fst Prod.snd ∧ ¬ MapsFibres f Prod.snd Prod.fst) ∧
    (∀ f : Diff, MapsFibres f Prod.fst Prod.fst → MapsFibres f Prod.snd Prod.snd →
      ∃ φ ψ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2, ∀ x y, f (x, y) = (φ x, ψ y)) := by sorry

end OMA.S_mo_350703_c2
