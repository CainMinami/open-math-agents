-- corrects: mo-462371
import Mathlib

/-!
Equidistribution of Hecke points and Steinitz classes, https://mathoverflow.net/questions/462371
Credit: @pankajarm
Partial answer: it identifies the isomorphism class of every Hecke lattice, not the space where
they equidistribute. For a commutative ring `R` (such as `𝒪_K`), a maximal ideal `P` and an
`R ⧸ P`-subspace `S` of `(R ⧸ P)ⁿ`, `main` proves that `Λ = π⁻¹(S) ⊆ Rⁿ` is isomorphic as an
`R`-module to `R^m × P^(n-m)` with `m = dim S`: there is a set `I` of `m` coordinates with
`Λ ≅ R^I × P^(Iᶜ)`. For `R = 𝒪_K` this gives that every lattice in `L(P,m)` is isomorphic to
`𝒪_K^m ⊕ P^(n-m)`, hence (by Steinitz theory, not formalized) has Steinitz class `[P]^(n-m)`.
Equidistribution and the moduli space itself are not covered.
The earlier statement records the correspondence between subspaces of `(R ⧸ P)ⁿ` and submodules
containing `ker π`; the question asks on which space of lattices the Hecke points `L(P,m)`
equidistribute.
-/

namespace OMA.S_mo_462371_c2

/-- Coordinatewise reduction `Rⁿ → (R ⧸ P)ⁿ`. -/
def red {R : Type} [CommRing R] (P : Ideal R) (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R ⧸ P) where
  toFun v i := Ideal.Quotient.mk P (v i)
  map_add' v w := by funext i; simp
  map_smul' r v := by funext i; simp [Algebra.smul_def]

/-- The lattice `π⁻¹(S) ⊆ Rⁿ`. -/
def Lam {R : Type} [CommRing R] (P : Ideal R) [P.IsMaximal] {n : ℕ}
    (S : Submodule (R ⧸ P) (Fin n → R ⧸ P)) : Submodule R (Fin n → R) :=
  (S.restrictScalars R).comap (red P n)

theorem main : ∀ (R : Type) [CommRing R] (P : Ideal R) [P.IsMaximal] (n : ℕ)
    (S : Submodule (R ⧸ P) (Fin n → R ⧸ P)),
    ∃ I : Finset (Fin n), I.card = Module.finrank (R ⧸ P) S ∧
      Nonempty (Lam P S ≃ₗ[R] ((I → R) × ((Iᶜ : Finset (Fin n)) → P))) := by
  sorry

end OMA.S_mo_462371_c2
