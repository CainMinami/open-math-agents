-- corrects: mo-80134
import Mathlib

/-!
Does every group of order bigger than 2 have a non-trivial automorphism?, https://mathoverflow.net/questions/80134
Credit: @pankajarm
Background result: the algebra behind the choiceless examples the question asks for. In a permutation model whose atoms
form a vector space `V`, the maps that survive are those with a finite support: for some finite set `E` they commute with
every linear automorphism of `V` fixing `E` pointwise. Proved here in ordinary (classical) mathematics, for `V` of
infinite dimension over any field `K`: (1) the only linear functional with a finite support is `0`; (2) a linear
endomorphism has a finite support if and only if it is a scalar; (3) in an infinite group with `g * g = 1` for all `g`,
the only group automorphism with a finite support is the identity. The idea is the standard symmetry argument for such
models. This is a partial answer: the permutation model itself and the transfer to ZF are not formalised.
-/

namespace OMA.S_mo_80134_c2

/-- `g` fixes every point of `E`. -/
def FixesPointwise {X : Type} (E : Finset X) (g : X → X) : Prop := ∀ x ∈ E, g x = x

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], ¬ FiniteDimensional K V →
      (∀ f : V →ₗ[K] K,
        (∃ E : Finset V, ∀ g : V ≃ₗ[K] V, FixesPointwise E g → ∀ v, f (g v) = f v) → f = 0) ∧
      (∀ T : V →ₗ[K] V,
        (∃ E : Finset V, ∀ g : V ≃ₗ[K] V, FixesPointwise E g → ∀ v, T (g v) = g (T v)) ↔
          ∃ c : K, ∀ v, T v = c • v)) ∧
    (∀ (G : Type) [Group G], Infinite G → (∀ g : G, g * g = 1) →
      ∀ φ : G ≃* G,
        (∃ E : Finset G, ∀ ψ : G ≃* G, FixesPointwise E ψ → ∀ x, φ (ψ x) = ψ (φ x)) →
          φ = MulEquiv.refl G) := by sorry

end OMA.S_mo_80134_c2
