-- corrects: arxiv-1810.05630
import Mathlib

/-!
# Long-time Strichartz estimates on generic flat tori

Source: Yu Deng, Pierre Germain, Larry Guth, Simon L. Rydin Myerson, *Strichartz estimates for the
Schrödinger equation on non-rectangular two-dimensional tori*, arXiv:1810.05630v3, Section 1.3,
Conjecture 1.1: "For p ≥ 2, generic (α_ij), and any ε > 0, ‖e^{itΔ̃} f‖_{L^p([0,T]×T^d)} ≲
N^ε [ N^{d/2 - (d+2)/p} + T^{1/p} ∑_{n=0}^d N^{n/2 - (n²+2n)/p} ] ‖f‖_{L²(T^d)},
provided Supp f̂ ⊂ B(0,N)."

**What was wrong.** The earlier statement quantified over all symmetric matrices of the region `E`,
indefinite ones included. A few lines before the conjecture the source fixes what `Δ̃` is:
"Δ̃ = (1/2π) ∑ α_ij ∂_i ∂_j, for a symmetric, positive definite, matrix (α_ij) = 2π AᵀA". Its
Remark 1.3 says that for indefinite matrices "a different set of exponents is found" when p ≤ 8.
The disproof that was filed uses indefinite matrices only.

**What changed.** The matrix is now required to be positive definite (`Matrix.PosDef`). The rest is
as before.

Notes.
* Symmetric matrices are given by their entries on and above the diagonal, so "Lebesgue measure
  zero" is Lebesgue measure on these coordinates.
* `E` is the source's region: entries in [-2,2], every eigenvalue of absolute value above 1.
* The constant may depend on d, p, ε and on the matrix, as the source says ("Implicit constants
  might of course not be uniform in (α_ij)"), but not on N, T or f.
* `T ≥ 1` and `N ≥ 1`: the source is about large times ("whether the factor T^{1/p} can be improved
  for large T"), after cutting [0,T] into pieces of length 1. For T < 1 and p slightly above 2 the
  bound fails for data focused at scale √T, so this range is not meant.
* `f` is given by its finitely many Fourier coefficients; its L² norm is written by Parseval. The
  torus is the unit cube. The time direction is the one of formula (1.7) up to t ↦ -t.
* The source proves d = 2, p ≥ 8 (Theorem 1.2).
-/

namespace OMA.S_arxiv_1810_05630_c2

open MeasureTheory

/-- Positions on and above the diagonal of a `d × d` matrix. -/
abbrev Upper (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

/-- The symmetric matrix with the given entries on and above the diagonal. -/
def symMatrix {d : ℕ} (a : Upper d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => a ⟨(min i j, max i j), le_trans (min_le_left i j) (le_max_left i j)⟩

/-- The source's region `E`: entries in `[-2,2]`, all eigenvalues of absolute value above `1`. -/
def InRegion {d : ℕ} (a : Upper d → ℝ) : Prop :=
  (∀ ij, |a ij| ≤ 2) ∧
    ∀ (e : ℝ) (v : Fin d → ℝ), v ≠ 0 → (symMatrix a).mulVec v = e • v → 1 < |e|

/-- The solution at time `t` and point `x`, for initial data with Fourier coefficients `f`. -/
noncomputable def evolution {d : ℕ} (a : Upper d → ℝ) (f : (Fin d → ℤ) →₀ ℂ) (t : ℝ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ k ∈ f.support, f k * Complex.exp
    ((2 * Real.pi * ((∑ i, (k i : ℝ) * x i) -
      t * ∑ i, ∑ j, symMatrix a i j * (k i : ℝ) * (k j : ℝ)) : ℝ) * Complex.I)

/-- Conjecture 1.1 of arXiv:1810.05630, for positive definite matrices as in its setting. -/
theorem main :
    ∀ d : ℕ, 0 < d →
      ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a → (symMatrix a).PosDef →
        ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
          ∃ K : ℝ, 0 < K ∧
            ∀ N T : ℝ, 1 ≤ N → 1 ≤ T →
              ∀ f : (Fin d → ℤ) →₀ ℂ,
                (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) := by
  sorry

end OMA.S_arxiv_1810_05630_c2
