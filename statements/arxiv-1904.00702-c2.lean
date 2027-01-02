-- corrects: arxiv-1904.00702
import Mathlib

/-!
# Is the intersection multiplicity of two sparse curves polynomial in the number of monomials?

Source: Pascal Koiran and Mateusz Skomra, *Intersection multiplicity of a sparse curve and a
low-degree curve*, https://arxiv.org/abs/1904.00702v2, Section 1, Question 1 (also in the abstract).

Quote: "Let F, G ∈ C[x, y] be two polynomials with at most t monomials each. What is the maximal
multiplicity of an isolated solution p = (a, b) ∈ (C \ {0})² of system (1)? In particular, is the
multiplicity of p polynomially bounded in t, i.e., bounded from above by t^c where c is some
absolute constant?" System (1) is `F(x, y) = G(x, y) = 0`.

**What was wrong.** The previous version stated Hajós' lemma on one univariate polynomial, a
classical result that the paper quotes.

**What changed.** `main` is now the precise part of Question 1, in the positive form: there is an
absolute constant `c` such that the multiplicity is at most `t ^ c`. The paper does not say which
answer it expects; a disproof answers the question too.

Notes.
* `LocalRing F G p` is `ℂ⟦x, y⟧ / (F(p + (x, y)), G(p + (x, y)))`, the completed local ring of the
  system at `p`. It is the zero ring if `p` is not a solution, and it has finite dimension exactly
  when `p` is not a solution or is an isolated one. Its dimension is then the intersection
  multiplicity at `p`.
* `Module.Finite` is the hypothesis that the solution is isolated. It excludes common components
  through `p`, and `F = 0` or `G = 0` at a solution.
-/

namespace OMA.S_arxiv_1904_00702_c2

open MvPolynomial

/-- The polynomial `F (p + (x, y))`, as a power series in `x` and `y`. -/
noncomputable def expandAt (p : Fin 2 → ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  MvPolynomial.toMvPowerSeries
    (aeval (fun i => (X i + C (p i) : MvPolynomial (Fin 2) ℂ)) F)

/-- The completed local ring at `p` of the system `F = G = 0`. -/
abbrev LocalRing (F G : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Type :=
  MvPowerSeries (Fin 2) ℂ ⧸
    (Ideal.span {expandAt p F, expandAt p G} : Ideal (MvPowerSeries (Fin 2) ℂ))

/-- Question 1 of arXiv:1904.00702, positive form: the multiplicity of an isolated solution with
nonzero coordinates is at most `t ^ c`, with `c` absolute. -/
theorem main :
    ∃ c : ℕ, ∀ (t : ℕ) (F G : MvPolynomial (Fin 2) ℂ),
      F.support.card ≤ t → G.support.card ≤ t →
      ∀ p : Fin 2 → ℂ, (∀ i, p i ≠ 0) → eval p F = 0 → eval p G = 0 →
        Module.Finite ℂ (LocalRing F G p) →
        Module.finrank ℂ (LocalRing F G p) ≤ t ^ c := by
  sorry

end OMA.S_arxiv_1904_00702_c2
