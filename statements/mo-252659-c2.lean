-- corrects: mo-252659
import Mathlib

/-!
Equivariant meromorphic functions, https://mathoverflow.net/questions/252659

We ask the general existence question. The compact higher-genus case
mentioned separately in the post is a special case, not a hypothesis.
-/
namespace OMA.S_mo_252659_c2

open Filter Topology

abbrev Sphere := Option ℂ

/-- Fractional linear transformations on the sphere, with none representing
infinity. Over ℂ any nonsingular matrix can be rescaled to determinant one. -/
def Mobius (g : Sphere → Sphere) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
    g none = (if c = 0 then none else some (a / c)) ∧
    ∀ z : ℂ, g (some z) =
      if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

variable {M : Type} [TopologicalSpace M]

/-- A covering complex atlas with holomorphic changes of coordinates. -/
def ComplexAtlas (A : M → OpenPartialHomeomorph M ℂ) : Prop :=
  (∀ x, x ∈ (A x).source) ∧
  ∀ x y p, p ∈ (A x).source → p ∈ (A y).source →
    DifferentiableAt ℂ (fun z => A y ((A x).symm z)) (A x p)

def Holomorphic (A : M → OpenPartialHomeomorph M ℂ) (h : M → M) : Prop :=
  Continuous h ∧ ∀ x, DifferentiableAt ℂ
    (fun z => A (h x) (h ((A x).symm z))) (A x x)

/-- A holomorphic map to the sphere, in the affine and reciprocal charts.
At a pole the reciprocal coordinate must vanish. -/
def SphereMeromorphic (A : M → OpenPartialHomeomorph M ℂ) (f : M → Sphere) : Prop :=
  ∀ x, ∃ u : ℂ → ℂ, DifferentiableAt ℂ u (A x x) ∧
    ((∀ᶠ z in 𝓝 (A x x), f ((A x).symm z) = some (u z)) ∨
     (u (A x x) = 0 ∧ ∀ᶠ z in 𝓝 (A x x), f ((A x).symm z) =
       if u z = 0 then none else some (u z)⁻¹))

/-- Index a subgroup by its elements. Paired closure and inverses make the
two injective enumerations faithful actions of the same group, with
multiplication given by composition and holomorphic inverses on M. -/
def FaithfulActions (A : M → OpenPartialHomeomorph M ℂ) {G : Type}
    (g : G → Sphere → Sphere) (h : G → M → M) : Prop :=
  Function.Injective g ∧ Function.Injective h ∧
  (∀ i, Mobius (g i)) ∧ (∀ i, Holomorphic A (h i)) ∧
  (∃ e, g e = id ∧ h e = id) ∧
  (∀ i j, ∃ k, g k = g i ∘ g j ∧ h k = h i ∘ h j) ∧
  (∀ i, ∃ j, g j ∘ g i = id ∧ h j ∘ h i = id)

theorem main : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M]
    (A : M → OpenPartialHomeomorph M ℂ), ComplexAtlas A →
    ∀ (G : Type) (g : G → Sphere → Sphere) (h : G → M → M),
    FaithfulActions A g h →
    ∃ f : M → Sphere, SphereMeromorphic A f ∧ ∀ i x, f (h i x) = g i (f x) := by sorry

end OMA.S_mo_252659_c2
