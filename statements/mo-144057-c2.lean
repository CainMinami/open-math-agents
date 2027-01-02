-- corrects: mo-144057
import Mathlib

/-!
The associated graded of a mixed Hodge module, https://mathoverflow.net/questions/144057
Credit: @pankajarm
Filtered-module facts behind "is `M ↦ gr^F M` faithful or full". A filtered module is a module with an increasing
exhaustive filtration that is `0` in low degrees, as the Hodge filtration is. Proved:
(1) faithful on strict morphisms (morphisms of Hodge modules are strict, by Saito): if `f` is strict and `gr f = 0`
then `f = 0`; (2) conservative: if `gr f` is bijective then `f` is bijective and carries the filtration onto the
filtration; (3) not full, for the rank one D-modules `O x^α` on `ℂ \ {0}`, here `ℂ[T;T⁻¹]` with `x d/dx` acting by
`θ α : T^n ↦ (n + α) T^n`, filtered by `F_p = everything` for `p ≥ 0` and `0` for `p < 0`: every `θ α` preserves `F_p`,
so its symbol on `gr^F` is zero and all `gr^F (O x^α)` are equal, but a nonzero D-linear map `O x^α → O x^β` exists
iff `α - β ∈ ℤ`. This is a partial answer: mixed Hodge modules themselves are not formalized, and extension groups
and Simpson's result are not covered.
-/

namespace OMA.S_mo_144057_c2

open LaurentPolynomial

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Increasing, exhaustive, and zero in low degrees. -/
def IsGoodFiltration (F : ℤ → Submodule R M) : Prop :=
  Monotone F ∧ (∀ x, ∃ p, x ∈ F p) ∧ ∃ p₀, ∀ p ≤ p₀, F p = ⊥

/-- `gr_p f : F_p / F_{p-1} → G_p / G_{p-1}` for a filtered map `f`. -/
def grMap (F : ℤ → Submodule R M) (G : ℤ → Submodule R N) (f : M →ₗ[R] N)
    (hf : ∀ p, ∀ x ∈ F p, f x ∈ G p) (p : ℤ) :
    (F p ⧸ (F (p - 1)).submoduleOf (F p)) →ₗ[R] (G p ⧸ (G (p - 1)).submoduleOf (G p)) :=
  Submodule.mapQ _ _ (f.restrict (hf p)) fun x hx => hf (p - 1) x.1 hx

end

/-- The action of `x d/dx` on `O x^α`, written on `ℂ[T;T⁻¹]`: `T^n ↦ (n + α) T^n`. -/
noncomputable def θ (α : ℂ) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ[T;T⁻¹] :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun n => ((n : ℂ) + α) • T n

/-- The filtration of `O x^α` with everything in degrees `p ≥ 0`. -/
noncomputable def hodge (p : ℤ) : Submodule ℂ ℂ[T;T⁻¹] := if 0 ≤ p then ⊤ else ⊥

theorem main :
    (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (F : ℤ → Submodule R M) (G : ℤ → Submodule R N), IsGoodFiltration F → IsGoodFiltration G →
      ∀ (f : M →ₗ[R] N) (hf : ∀ p, ∀ x ∈ F p, f x ∈ G p),
        ((∀ p x, f x ∈ G p → ∃ y ∈ F p, f y = f x) → (∀ p, grMap F G f hf p = 0) → f = 0) ∧
        ((∀ p, Function.Bijective (grMap F G f hf p)) →
          Function.Bijective f ∧ ∀ p, (F p).map f = G p)) ∧
    (∀ α p, ∀ m ∈ hodge p, θ α m ∈ hodge p) ∧
    (∀ α β : ℂ, (∃ f : ℂ[T;T⁻¹] →ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹], f ≠ 0 ∧ ∀ m, f (θ α m) = θ β (f m)) ↔
      ∃ n : ℤ, α - β = n) := by sorry

end OMA.S_mo_144057_c2
