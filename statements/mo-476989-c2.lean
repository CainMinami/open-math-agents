-- corrects: mo-476989
import Mathlib

/-!
Is a localised "restricted symmetry" automorphism implementable as a unitary operator on the GNS Hilbert space?,
https://mathoverflow.net/questions/476989
Credit: @pankajarm
Partial answer: a criterion, for any `*`-automorphism `α` of a unital `*`-algebra `A` (such as `α_g^L` on the quasilocal
algebra) and a cyclic representation `π` of `A` on a Hilbert space `H` with cyclic unit vector `Ω` and state
`ω(a) = ⟨Ω, π(a) Ω⟩`. (1) If `π` is irreducible (`ω` is pure), a unitary `U` with `U π(a) = π(α(a)) U` exists if and only if
`ω ∘ α` is a vector state `⟨ξ, π(·) ξ⟩` of `π`. (2) If `ω ∘ α = ω`, such a `U` exists with `U Ω = Ω`; no irreducibility is
needed. (3) If such a `U` exists and `π(aᵢ) → T` in the weak operator topology, then `π(α(aᵢ)) → U T U⁻¹`.
Whether the criterion in (1) holds for `α_g^L` and the topologically ordered state of the question is left open here.
-/

namespace OMA.S_mo_476989_c2

open Filter Topology

/-- `π` has no closed invariant subspaces other than `0` and the whole space. -/
def Irreducible {A H : Type} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤

/-- The unitary `U` implements the automorphism `α` in the representation `π`. -/
def Implements {A H : Type} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ a x, U (π a x) = π (α a) (U x)

theorem main : ∀ (A H : Type) [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (α : A ≃⋆ₐ[ℂ] A),
    ‖Ω‖ = 1 → DenseRange (fun a => π a Ω) →
    (Irreducible π → ((∃ U, Implements π α U) ↔
      ∃ ξ : H, ∀ a, inner ℂ Ω (π (α a) Ω) = inner ℂ ξ (π a ξ))) ∧
    ((∀ a, inner ℂ Ω (π (α a) Ω) = inner ℂ Ω (π a Ω)) → ∃ U, Implements π α U ∧ U Ω = Ω) ∧
    (∀ U, Implements π α U → ∀ (ι : Type) (l : Filter ι) (a : ι → A) (T : H →L[ℂ] H),
      (∀ x y, Tendsto (fun i => inner ℂ x (π (a i) y)) l (𝓝 (inner ℂ x (T y)))) →
      ∀ x y, Tendsto (fun i => inner ℂ x (π (α (a i)) y)) l (𝓝 (inner ℂ x (U (T (U.symm y)))))) := by sorry

end OMA.S_mo_476989_c2
