-- corrects: mo-235586
import Mathlib

/-!
https://mathoverflow.net/questions/235586

We use the developed universal cover model of a complete affine manifold.
Local inverses of p give the affine coordinates. The fiber condition describes
the quotient by H. Local affinity means that in these coordinates each group
element is locally represented by an invertible affine map. Smoothness is joint.

Individual lifts are unique modulo H, so their classes multiply in N(H)/H.
There is no assumption that the lifts can be chosen homomorphically.
The second assertion treats an action already given on the universal cover.
-/

namespace OMA.S_mo_235586_c2
open Filter Topology
open scoped Manifold ContDiff

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Aff (n : ℕ) := AffineEquiv ℝ (V n) (V n)

def LocallyAffine {n : ℕ} {M : Type} (p : V n → M) (f : M → M) : Prop :=
  ∀ x, ∃ A : Aff n, ∀ᶠ y in 𝓝 x, f (p y) = p (A y)

theorem main :
    ∀ (n d : ℕ) (M G : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (V n) M]
      [IsManifold 𝓘(ℝ, V n) ∞ M] [Group G] [TopologicalSpace G] [T2Space G]
      [ChartedSpace (V d) G] [LieGroup 𝓘(ℝ, V d) ∞ G]
      (p : V n → M) (H : Subgroup (Aff n)),
    Function.Surjective p → IsCoveringMap p →
    IsLocalDiffeomorph 𝓘(ℝ, V n) 𝓘(ℝ, V n) ∞ p →
    (∀ x y, p x = p y ↔ ∃ h ∈ H, h x = y) →
    (∀ a : G →* Equiv.Perm M,
      ContMDiff (𝓘(ℝ, V d).prod 𝓘(ℝ, V n)) 𝓘(ℝ, V n) ∞
        (fun z : G × M => a z.1 z.2) →
      ((∀ g, LocallyAffine p (a g)) ↔
        ∀ g, ∃ A ∈ Subgroup.normalizer (H : Set (Aff n)), (∀ x, a g (p x) = p (A x)) ∧
          ∀ B : Aff n, (∀ x, a g (p x) = p (B x)) ↔ B * A⁻¹ ∈ H)) ∧
    (∀ ρ : G →* Aff n,
      ContMDiff (𝓘(ℝ, V d).prod 𝓘(ℝ, V n)) 𝓘(ℝ, V n) ∞
        (fun z : G × V n => ρ z.1 z.2) →
      ((∀ g, ρ g ∈ Subgroup.normalizer (H : Set (Aff n))) ↔
        ∃ a : G →* Equiv.Perm M,
          ContMDiff (𝓘(ℝ, V d).prod 𝓘(ℝ, V n)) 𝓘(ℝ, V n) ∞
            (fun z : G × M => a z.1 z.2) ∧
          (∀ g, LocallyAffine p (a g)) ∧ ∀ g x, a g (p x) = p (ρ g x))) := by sorry

end OMA.S_mo_235586_c2
