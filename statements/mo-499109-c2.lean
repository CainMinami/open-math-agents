-- corrects: mo-499109
import Mathlib

/-!
Existence of two-sided Pimsner-Popa basis and subfactor planar algebra, https://mathoverflow.net/questions/499109
Credit: @pankajarm
Partial answer: algebraic consequences of a (two-sided) Pimsner-Popa basis. M is a *-algebra over ℂ, N ⊆ M a
subalgebra and E : M → M any map with values in N that commutes with *. For a basis b (∑ bᵢ E(bᵢ* y) = y): the
right expansion ∑ E(y bᵢ) bᵢ* = y holds; ∑ bᵢ bᵢ* does not depend on the basis; ∑ bᵢ x bᵢ* is central for x ∈ N' ∩ M.
If b is two-sided then ∑ bᵢ* bᵢ = ∑ bᵢ bᵢ*; if moreover M has trivial center and a tracial linear τ with τ(1) = 1,
then for x ∈ N' ∩ M both ∑ bᵢ x bᵢ* and ∑ bᵢ* x bᵢ equal the scalar τ(∑ bᵢ bᵢ*) τ(x) times 1. Consequences for planar algebras are not covered.
-/

namespace OMA.S_mo_499109_c2

/-- `b` is a (left) Pimsner-Popa basis for `E`. -/
def IsBasis {M : Type} [Ring M] [StarRing M] (E : M → M) {n : ℕ} (b : Fin n → M) : Prop :=
  ∀ y, ∑ i, b i * E (star (b i) * y) = y

theorem main :
    ∀ (M : Type) [Ring M] [StarRing M] [Algebra ℂ M] (N : Subalgebra ℂ M) (E : M → M),
      (∀ y, E y ∈ N) → (∀ y, E (star y) = star (E y)) →
      (∀ (n : ℕ) (b : Fin n → M), IsBasis E b →
        (∀ y, ∑ i, E (y * b i) * star (b i) = y) ∧
        (∀ (m : ℕ) (c : Fin m → M), IsBasis E c →
          ∑ i, c i * star (c i) = ∑ i, b i * star (b i)) ∧
        (∀ x, (∀ a ∈ N, a * x = x * a) →
          ∀ y, y * ∑ i, b i * x * star (b i) = (∑ i, b i * x * star (b i)) * y) ∧
        (IsBasis E (fun i => star (b i)) → ∑ i, star (b i) * b i = ∑ i, b i * star (b i))) ∧
      (∀ τ : M →ₗ[ℂ] ℂ, τ 1 = 1 → (∀ a b, τ (a * b) = τ (b * a)) →
        (∀ a : M, (∀ y, y * a = a * y) → ∃ c : ℂ, a = algebraMap ℂ M c) →
        ∀ (n : ℕ) (b : Fin n → M), IsBasis E b → IsBasis E (fun i => star (b i)) →
        ∀ x, (∀ a ∈ N, a * x = x * a) →
          ∑ i, b i * x * star (b i) = algebraMap ℂ M (τ (∑ i, b i * star (b i)) * τ x) ∧
          ∑ i, star (b i) * x * b i = algebraMap ℂ M (τ (∑ i, b i * star (b i)) * τ x)) := by sorry

end OMA.S_mo_499109_c2
