-- corrects: mo-406009
import Mathlib

/-!
Group completion of the groupoid of even finite sets and even permutations, https://mathoverflow.net/questions/406009
Credit: @pankajarm

Partial answer: only the fundamental groups of the two completions, in algebraic form. By the group completion theorem (Denis
Nardin's comment) the component of the completion is BA_∞⁺, resp. BΣ_∞⁺, so its π₁ is the abelianization of A_∞, resp. Σ_∞.
A homomorphism from A_∞ or Σ_∞ to a commutative group M is a family of homomorphisms on the finite stages that does not
change under adding fixed points. `main` proves: (1) every such family on the groups A_{2n} is trivial, so A_∞ has trivial
abelianization; (2) every such family on the groups Σ_n is given by the sign and the value c of the transposition of Σ₂,
and every c with c² = 1 occurs, so the abelianization of Σ_∞ is ℤ/2. The homotopy theory itself (the theorem just quoted,
higher homotopy groups, the spectrum) and the braid case are not formalized.
-/

namespace OMA.S_mo_406009_c2

open Equiv

/-- The block sum `σ ⊕ τ`, the additive monoidal structure on finite sets and permutations. -/
def blockSum {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) : Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr σ τ)

/-- A family of homomorphisms on the groups `Σ_n` that is unchanged under adding one fixed point. -/
def Stable {M : Type} [CommGroup M] (φ : ∀ n : ℕ, Perm (Fin n) →* M) : Prop :=
  ∀ (n : ℕ) (σ : Perm (Fin n)), φ (n + 1) (blockSum σ (1 : Perm (Fin 1))) = φ n σ

/-- A family of homomorphisms on the groups `A_{2n}` that is unchanged under adding two fixed points. -/
def EvenStable {M : Type} [CommGroup M] (ψ : ∀ n : ℕ, alternatingGroup (Fin (2 * n)) →* M) : Prop :=
  ∀ (n : ℕ) (σ : alternatingGroup (Fin (2 * n))) (τ : alternatingGroup (Fin (2 * (n + 1)))),
    (τ : Perm (Fin (2 * n + 2))) = blockSum (σ : Perm (Fin (2 * n))) (1 : Perm (Fin 2)) → ψ (n + 1) τ = ψ n σ

theorem main : ∀ (M : Type) [CommGroup M],
    (∀ ψ : ∀ n : ℕ, alternatingGroup (Fin (2 * n)) →* M, EvenStable ψ → ∀ n σ, ψ n σ = 1) ∧
    (∀ φ : ∀ n : ℕ, Perm (Fin n) →* M, Stable φ →
      ∀ n σ, φ n σ = if Perm.sign σ = 1 then 1 else φ 2 (swap 0 1)) ∧
    (∀ c : M, c ^ 2 = 1 → ∃ φ : ∀ n : ℕ, Perm (Fin n) →* M, Stable φ ∧ φ 2 (swap 0 1) = c) := by sorry

end OMA.S_mo_406009_c2
