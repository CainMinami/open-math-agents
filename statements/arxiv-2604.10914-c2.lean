-- corrects: arxiv-2604.10914
import Mathlib

/-!
# The primal constraint: how many free parameters a level-one form with fixed constant term has

Source: https://arxiv.org/abs/2604.10914 (Jian Zhou, *Cusp Form Dimensions, Lattice Uniqueness, and
LP Sharpness for Sphere Packing in Dimensions 8 and 24*), the proposition of Section 4 (The Primal
Constraint): if `dim S_{d/2}(SL₂(ℤ)) = 0`, every even unimodular lattice of rank `d` has the same
theta series, and if `dim S_{d/2} ≤ 1` the theta series has at most one free parameter.
Credit: @pankajarm

This is a background result for the site's condition 1. A theta series of an even unimodular
lattice of rank `d` is a modular form of weight `d/2` for `SL₂(ℤ)` with constant term 1; that
fact is not formalized here, and `main` is stated for all level-one modular forms. For
`d ≡ 0 (mod 8)`, `d ≥ 8`, `k = d/2`, `main` proves: if `d ≤ 16`, two forms of weight `k` with the
same constant term of the `q`-expansion are equal; if `24 ≤ d ≤ 40`, there is a nonzero cusp form
`F` such that the forms with a given constant term are exactly `f + c F` (`c ∈ ℂ`); if `d ≥ 48`,
there are two linearly independent cusp forms of weight `k` (the paper's `dim S_{d/2} ≥ 2`).
Not covered: the theta series themselves, condition 2 (the `Γ₀(2)` dual obstruction of Cohn and
Triantafillou), condition 3 (extremal Narain CFTs) and the conjectured equivalence.

Earlier edition. The edition arxiv-2604.10914 (proof in PR 179251, a batch PR by pankajarm; flag of
2026-12-13) states the dimension count `dim S_{d/2}(SL₂(ℤ)) ≤ 1 ↔ d ≤ 40` for `d ≡ 0 (mod 8)`; its
route through Mathlib's `CuspForm.discriminantEquiv` and `ModularForm.dimension_level_one` is reused here.
Earlier work. The proposition is the paper's (classical, via the dimension formula). No earlier
Lean proof of it found (no GitHub search run, per this pool's rule).
-/

open scoped MatrixGroups

namespace OMA.S_arxiv_2604_10914_c2

/-- The constant term `a₀(f)` of the `q`-expansion of a level-one modular form. -/
noncomputable def constTerm {k : ℤ} (f : ModularForm 𝒮ℒ k) : ℂ := (UpperHalfPlane.qExpansion 1 f).coeff 0

theorem main : ∀ d : ℕ, 8 ≤ d → d % 8 = 0 →
    (d ≤ 16 → ∀ f g : ModularForm 𝒮ℒ ((d / 2 : ℕ) : ℤ), constTerm f = constTerm g → f = g) ∧
    (24 ≤ d → d ≤ 40 → ∃ F : CuspForm 𝒮ℒ ((d / 2 : ℕ) : ℤ), F ≠ 0 ∧
      ∀ f g : ModularForm 𝒮ℒ ((d / 2 : ℕ) : ℤ),
        constTerm g = constTerm f ↔ ∃ c : ℂ, g = f + c • CuspForm.toModularFormₗ F) ∧
    (48 ≤ d → ∃ F G : CuspForm 𝒮ℒ ((d / 2 : ℕ) : ℤ), LinearIndependent ℂ ![F, G]) := by
  sorry

end OMA.S_arxiv_2604_10914_c2
