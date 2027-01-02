-- corrects: arxiv-2610.10894
import Mathlib

/-!
# Traces and characteristic polynomials of elements of SU(n, 1)

Source: https://arxiv.org/abs/2610.10894 (Ángel Cano, Hector Castro, Nikolay Gusevskii, *Splitting fields
of complex hyperbolic groups: matrix extraction, Hermitian descent, and spectral fields*). The site
question: for a Zariski-dense `Γ < SU(3,1)` with a regular loxodromic element, decide whether traces and
spectra determine a field over which `Γ` is realized in the standard unitary form (the splitting-field
problem), in particular in the quasi-split rank-two case.
Credit: @pankajarm

`SU(n, 1)` is modelled as the complex `(n+1) × (n+1)` matrices `A` with `Aᴴ J A = J` and `det A = 1`,
for the form `J = diag(1, …, 1, -1)` (every Hermitian form of signature `(n, 1)` gives a conjugate group).

This is a background result on the trace and spectral data the problem is about. `main` proves: for
every `A ∈ SU(n, 1)`, `tr (A⁻¹) = conj (tr A)` (so the trace field of any subgroup is stable under complex
conjugation) and `conj (χ_A) = (-1)^(n+1) · reverse (χ_A)` for the characteristic polynomial `χ_A` (so
the eigenvalues, with multiplicity, are permuted by `λ ↦ 1 / conj λ`); and for `A ∈ SU(3, 1)`,
`χ_A = X⁴ - τ X³ + σ X² - conj τ · X + 1` with `τ = tr A` and `σ` real, so the spectrum `E(A)` is fixed
by `tr A` and one real number. The splitting-field problem itself (fields of definition, Hermitian
descent, the quasi-split rank-two case) is not covered.

Earlier edition. The edition arxiv-2610.10894 (flag of 2026-12-13, citing PR 177960) states only that
-1/3 is not a square in ℚ_p(i) for p = 2, 3 (Corollary 11.2 of the paper).
Earlier work. These identities are classical facts on unitary groups of Hermitian forms, used throughout
the paper and the complex hyperbolic literature (for example Goldman's book on complex hyperbolic geometry
for SU(2,1)). No earlier Lean proof found (no GitHub search run: project rule for this pool).
-/
namespace OMA.S_arxiv_2610_10894_c2

open Matrix Polynomial

/-- The Hermitian form of signature `(n, 1)` on `ℂ^{n+1}`: `J = diag(1, …, 1, -1)`. -/
noncomputable def formJ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun i => if i = Fin.last n then -1 else 1

/-- `A ∈ SU(n, 1)`: `A` preserves the form, `Aᴴ J A = J`, and `det A = 1`. -/
def IsSU (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  Aᴴ * formJ n * A = formJ n ∧ A.det = 1

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), IsSU n A →
      A⁻¹.trace = star A.trace ∧
      A.charpoly.map (starRingEnd ℂ) = (-1) ^ (n + 1) * A.charpoly.reverse) ∧
    (∀ A : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℂ, IsSU 3 A →
      ∃ σ : ℝ, A.charpoly =
        X ^ 4 - C A.trace * X ^ 3 + C (σ : ℂ) * X ^ 2 - C (star A.trace) * X + 1) := by
  sorry

end OMA.S_arxiv_2610_10894_c2
