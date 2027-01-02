-- corrects: mo-506793
import Mathlib

/-!
Does every topologically trivial compact Lie group bundle have to be (locally) trivial as a
bundle of Lie groups?, https://mathoverflow.net/questions/506793
Credit: @pankajarm
This is a partial answer, for zero-dimensional fibres only; fibres of positive dimension, the main case, are not covered.
`main`: for a continuously varying family of group laws on a finite (equivalently, discrete compact Lie) fibre `G` over a
preconnected base `B`, the law itself is constant in the base point, so all fibres are isomorphic as Lie groups and the
identity is a trivialization preserving the group structure. This case is elementary: a continuous map from a
connected space to a discrete one is constant.
Modelling, with the structure taken from the earlier edition of this problem: as in the post, the bundle is taken in
the trivial form `G × B`, and the fibrewise multiplication and the identity section are continuous. Continuity of the
fibrewise inversion is also part of the structure; the post does not list it.
The idea that continuity forbids the isomorphism type from jumping is the asker's (cws).
-/

namespace OMA.S_mo_506793_c2

/-- A continuously varying family of group laws on a fixed space `G`, indexed by a base `B`:
the fibre over `x : B` is `G` with multiplication `mul x`, inverse `inv x`, unit `one x`. -/
structure ContinuousFamilyOfGroupLaws (B G : Type) [TopologicalSpace B] [TopologicalSpace G] where
  mul : B → G → G → G
  inv : B → G → G
  one : B → G
  continuous_mul : Continuous fun p : B × G × G => mul p.1 p.2.1 p.2.2
  continuous_inv : Continuous fun p : B × G => inv p.1 p.2
  continuous_one : Continuous one
  mul_assoc : ∀ x a b c, mul x (mul x a b) c = mul x a (mul x b c)
  one_mul : ∀ x a, mul x (one x) a = a
  mul_one : ∀ x a, mul x a (one x) = a
  mul_left_inv : ∀ x a, mul x (inv x a) a = one x

/-- A homeomorphism that is also an isomorphism between two group laws. -/
def IsTopologicalGroupIso {G H : Type} [TopologicalSpace G] [TopologicalSpace H]
    (mulG : G → G → G) (mulH : H → H → H) (e : G ≃ H) : Prop :=
  Continuous e ∧ Continuous e.symm ∧ ∀ a b, e (mulG a b) = mulH (e a) (e b)

theorem main :
    ∀ (B G : Type) [TopologicalSpace B] [PreconnectedSpace B] [TopologicalSpace G]
      [Finite G] [DiscreteTopology G]
      (law : ContinuousFamilyOfGroupLaws B G) (x₀ : B),
      (∀ x, law.mul x = law.mul x₀ ∧ law.inv x = law.inv x₀ ∧ law.one x = law.one x₀) ∧
      ∃ h : B → (G ≃ G),
        Continuous (fun p : B × G => h p.1 p.2) ∧
        Continuous (fun p : B × G => (h p.1).symm p.2) ∧
        ∀ x, IsTopologicalGroupIso (law.mul x) (law.mul x₀) (h x) := by sorry

end OMA.S_mo_506793_c2
