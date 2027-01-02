-- corrects: mo-477343
import Mathlib

/-!
# Most eigenvalues of the random Koopman matrix lie near the unit circle

Source: https://mathoverflow.net/questions/477343
Credit: @pankajarm

The site's problem text for `mo-477343` reads:

  Let $U\in\mathbb{R}^{(n+1)\times(n+1)}$ have i.i.d. entries $U_{ij}\sim N(0,1)$, let
  $G=UU^{*}$ ($=UU^{T}$), and define the $n\times n$ matrices
  $$(G_{xx})_{ij}=G_{i,j},\qquad (G_{yx})_{ij}=G_{i+1,j}\qquad(1\le i,j\le n),$$
  and the random Koopman matrix $K=G_{xx}^{+}G_{yx}$, where $G_{xx}^{+}$ is the
  Moore–Penrose pseudoinverse. Explain (ideally prove, e.g. in the limit $n\to\infty$) why
  most eigenvalues of $K$ lie on, or very close to, the complex unit circle.

  Known (numerical evidence from the source): for $n=260$ a plot of the eigenvalues of $K$
  in the complex plane typically shows most of them on the unit circle.

  What counts as a solution: a mathematical explanation/proof of this concentration (or a
  precise statement of what is true about the spectrum of $K$), or pointers to the relevant
  theory.

The parent statement `mo-477343` (flagged in review issue 268201) states only the
deterministic step `G_yx = Cᵀ G_xx` (so `K` is similar to a transposed companion matrix); it
has no random matrix and no eigenvalue concentration. This edition states the concentration
itself, in the precise form given in Christopher Sorg's answer: for every fixed
`0 < ρ < 1`, the fraction of eigenvalues `λ` of `K` (counted with algebraic multiplicity)
with `1 - ρ ≤ |λ| ≤ (1 - ρ)⁻¹` tends to `1` in probability as `n → ∞`.

Formalization. A sample of `U` is `U : Fin (n + 1) → Fin (n + 1) → ℝ` (`U i j` is the
entry in row `i`, column `j`, indices from `0`), with law `gaussianMatrix n`, the product
of `(n + 1)²` copies of `N(0,1)`. `gram U` is `U` times its transpose; `Gxx U` and `Gyx U`
are the two `n × n` blocks above (row `i + 1` of `G` is `Fin.succ i`). Mathlib has no
Moore–Penrose pseudoinverse, so `koopman U` uses the matrix inverse `⁻¹`; the first
conjunct of `main` proves that `G_xx` is invertible with probability one, and the
pseudoinverse of an invertible matrix is its inverse, so `koopman U` equals `K` outside a
null set. The eigenvalues of `K` are the complex roots of its characteristic polynomial,
with multiplicity (`eigenvalues U`), and `annulusFraction ρ U` is the number of them in the
closed annulus divided by `n`. Convergence in probability is stated directly: for every
`ε > 0`, the probability that `|annulusFraction ρ U - 1| ≥ ε` tends to `0` (the measure is
applied to the set as written; no measurability of this set is assumed).

Scope: main proves the radial half of the answer's claim (the fraction of eigenvalues in
every fixed annulus `1 - ρ ≤ |λ| ≤ (1 - ρ)⁻¹` tends to `1` in probability) and that
`G_xx` is almost surely invertible. It does not state the angular half (that the arguments
of the eigenvalues become asymptotically uniform on `[0, 2π)`, i.e. that the empirical
spectral measure tends to arclength measure on the unit circle), gives no rate, and does
not claim any eigenvalue lies exactly on the circle for finite `n`.

Earlier work:
- Christopher Sorg, answer 509517 to this MathOverflow question, answered 2026-03-26 and
  rewritten 2026-04-24 (https://mathoverflow.net/a/509517). It states
  this claim, shows that `K` is similar to the transposed companion matrix of
  `z^n - c_n z^(n-1) - ... - c_1`, where `P_V u_{n+1} = ∑ c_j u_j`, bounds the tails of the
  `c_j`, and concludes with the Hughes–Nikeghbali theorem on zeros of polynomials with
  `log(1 + ∑|c_j|) - ½ log|c_1| = o(n)`. The proof of this edition follows that route,
  with the radial part of the Hughes–Nikeghbali bound replaced by the elementary Mahler
  measure bound `∏ max(1, |λ|) ≤ 1 + ∑ |c_j|` together with `∏ |λ| = |c_1|`, and the exact
  law of the `c_j` replaced by cruder small-ball bounds that use one Gaussian coordinate at
  a time.
- C. P. Hughes and A. Nikeghbali, The zeros of random polynomials cluster uniformly near
  the unit circle, Compositio Math. 144 (2008) 734–746.
- The parent statement `mo-477343` (the companion-matrix similarity, credited to yhay81)
  and its merged proof, reused as a helper lemma in the proof of this edition.
- The mathematics is published in the answer above; we claim only this Lean 4 formulation
  and proof.
-/

namespace OMA.S_mo_477343_c2

open MeasureTheory ProbabilityTheory Filter Topology

/-- The law of an `(n + 1) × (n + 1)` matrix with i.i.d. `N(0,1)` entries. -/
noncomputable def gaussianMatrix (n : ℕ) : Measure (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The Gram matrix `G = U Uᵀ`. -/
def gram {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of U * (Matrix.of U).transpose

/-- `(G_xx)_{ij} = G_{i,j}` for `1 ≤ i, j ≤ n` (indices from `0` here). -/
def Gxx {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (gram U).submatrix Fin.castSucc Fin.castSucc

/-- `(G_yx)_{ij} = G_{i+1,j}` for `1 ≤ i, j ≤ n` (indices from `0` here). -/
def Gyx {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (gram U).submatrix Fin.succ Fin.castSucc

/-- The random Koopman matrix `K = G_xx⁻¹ G_yx`. -/
noncomputable def koopman {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Gxx U)⁻¹ * Gyx U

/-- The eigenvalues of `K` in `ℂ`, with algebraic multiplicity. -/
noncomputable def eigenvalues {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Multiset ℂ :=
  ((koopman U).charpoly.map (algebraMap ℝ ℂ)).roots

/-- The fraction of the `n` eigenvalues of `K` with `1 - ρ ≤ |λ| ≤ (1 - ρ)⁻¹`. -/
noncomputable def annulusFraction (ρ : ℝ) {n : ℕ} (U : Fin (n + 1) → Fin (n + 1) → ℝ) : ℝ :=
  ((eigenvalues U).countP (fun z : ℂ => 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹) : ℝ) / n

/-- `G_xx` is almost surely invertible, and for every fixed `0 < ρ < 1` the fraction of
eigenvalues of `K` in the annulus `1 - ρ ≤ |λ| ≤ (1 - ρ)⁻¹` tends to `1` in probability. -/
theorem main :
    (∀ n : ℕ, gaussianMatrix n {U | (Gxx U).det = 0} = 0) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => gaussianMatrix n {U | ε ≤ |annulusFraction ρ U - 1|})
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_477343_c2
