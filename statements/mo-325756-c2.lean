-- corrects: mo-325756
import Mathlib

/-!
How many algebraic closures can a field have? https://mathoverflow.net/questions/325756
Credit: @pankajarm
Background result: an analogue, not an answer. The question is about ZF without choice; Lean has choice, so an algebraic
closure there is unique up to isomorphism. Here "closure" is replaced by "closure with an action of a group G by
field automorphisms fixing K", and "isomorphic" by "isomorphic by a K-algebra isomorphism commuting with the actions". This is counting algebraic closures of K
in the category of sets with G-action, where choice fails for nontrivial G, and the count can differ from 1. Proved:
(1) for any K and G, such closures up to isomorphism correspond to homomorphisms G -> Aut(Kbar/K) up to conjugation;
(2) for K = R and G of order 2 there are exactly two, C with the trivial action and C with complex conjugation: in this
setting two non-isomorphic closures do not force a third;
(3) for K = F_p and G = Z there are infinitely many.
Nothing is claimed about models of ZF.
-/

namespace OMA.S_mo_325756_c2

/-- Equivariant `K`-isomorphism of two fields with `G`-action. -/
def EquivariantIso {G K L M : Type} [Group G] [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] (ρ : G →* (L ≃ₐ[K] L)) (σ : G →* (M ≃ₐ[K] M)) : Prop :=
  ∃ e : L ≃ₐ[K] M, ∀ g x, e (ρ g x) = σ g (e x)

/-- The group `{1, -1}` acting on `ℂ`, with `-1` acting as complex conjugation. -/
noncomputable def conjAction : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun u := if u = 1 then 1 else Complex.conjAe
  map_one' := by simp
  map_mul' u v := by
    have h : Complex.conjAe * Complex.conjAe = 1 := by
      ext x; exact Complex.conj_conj x
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [h]

theorem main :
    (∀ (G K : Type) [Group G] [Field K],
      (∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (ρ : G →* (L ≃ₐ[K] L)),
        ∃ τ : G →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), EquivariantIso ρ τ) ∧
      (∀ τ τ' : G →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K),
        EquivariantIso τ τ' ↔ ∃ c : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
          ∀ g, τ' g = c * τ g * c⁻¹)) ∧
    (¬ EquivariantIso (1 : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ)) conjAction ∧
      ∀ (L : Type) [Field L] [Algebra ℝ L] [IsAlgClosure ℝ L] (ρ : ℤˣ →* (L ≃ₐ[ℝ] L)),
        EquivariantIso ρ (1 : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ)) ∨ EquivariantIso ρ conjAction) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ τ : ℕ → (Multiplicative ℤ →*
        (AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p))),
      ∀ m n, m ≠ n → ¬ EquivariantIso (τ m) (τ n)) := by sorry

end OMA.S_mo_325756_c2
