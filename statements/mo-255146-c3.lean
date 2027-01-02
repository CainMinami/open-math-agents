-- corrects: mo-255146-c2
import Mathlib

/-!
# Full spectrum and two-sided eigenvalue bounds for leading Sylvester-Kac blocks

Source: https://mathoverflow.net/questions/255146

The source asks to determine all eigenvalues of the r x r leading principal
submatrix A_r of the n x n Clement-Kac-Sylvester tridiagonal matrix (1 < r <= n/2),
or to establish lower and upper bounds for them, together with the asymptotic
leading constant discussed in the comments.

The previous edition mo-255146-c2 proves sharp bounds and asymptotics only for the
spectral radius (plus an upper bound on complex moduli), omitting reality,
simplicity, symmetry about zero, the exact Krawtchouk characteristic polynomial
description from mo-255146, and explicit lower and upper bounds for the remaining
eigenvalues.

Here we establish the complete spectral description of A_r for all 1 < r <= n/2:
1. All r eigenvalues are real and simple, given by a strictly increasing tuple
   eig n r : Fin r -> ℝ that factors (clement n r).charpoly linearly over ℂ.
2. The characteristic polynomial equals r! times the binary Krawtchouk polynomial
   (reusing the clement and krawtchouk definitions from mo-255146 and mo-255146-c2).
3. The spectrum is symmetric about 0: eig n r (Fin.rev j) = -eig n r j.
4. Every eigenvalue satisfies Cauchy interlacing bounds with the full
   Clement-Kac-Sylvester spectrum {-(n-1) + 2k}.
5. Every nonnegative eigenvalue satisfies a sharp Ostrowski-Toeplitz upper bound
   involving 2 sqrt((r-1)(n-r+1)) cos(pi (r-j)/(r+1)), which is strictly sharper
   than 2 sqrt(r(n-r)) and gives O(1) bounds near the center when r = gamma n.
6. Every positive eigenvalue satisfies a sharp two-parameter Ostrowski-Toeplitz
   lower bound family obtained from trailing (r-k) x (r-k) principal blocks,
   strengthening the spectral-radius lower bound of mo-255146-c2 to all positive
   eigenvalues.
7. For every fixed rank s >= 1 from the top, the s-th largest eigenvalue divided
   by n converges to 2 sqrt(gamma (1 - gamma)) whenever r(n)/n -> gamma in [0, 1/2],
   extending the spectral-radius asymptotic of mo-255146-c2.
-/

namespace OMA.S_mo_255146_c3

open Filter Topology

def clement (n r : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j =>
  if j.val = i.val + 1 then (n : ℂ) - 1 - i.val
  else if i.val = j.val + 1 then i.val else 0

noncomputable def krawtchouk (n : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  PowerSeries.coeff r
    (PowerSeries.rescale (-1 : ℂ) (PowerSeries.binomialSeries ℂ (((n : ℂ) - 1 - z) / 2)) *
      PowerSeries.binomialSeries ℂ (((n : ℂ) - 1 + z) / 2))

theorem main :
    ∃ eig : ∀ n r : ℕ, Fin r → ℝ,
      (∀ n r : ℕ, 1 < r → 2 * r ≤ n →
        StrictMono (eig n r) ∧
        (clement n r).charpoly =
          ∏ j : Fin r, (Polynomial.X - Polynomial.C (eig n r j : ℂ)) ∧
        (∀ z : ℂ, (clement n r).charpoly.eval z = (r.factorial : ℂ) * krawtchouk n z r) ∧
        (∀ j : Fin r, eig n r (Fin.rev j) = -eig n r j) ∧
        (∀ j : Fin r,
          -((n : ℝ) - 1) + 2 * (j.val : ℝ) ≤ eig n r j ∧
          eig n r j ≤ (n : ℝ) - 2 * (r : ℝ) + 1 + 2 * (j.val : ℝ)) ∧
        (∀ j : Fin r, r ≤ 2 * j.val + 1 →
          eig n r j ≤ 2 * Real.sqrt (((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) + 1)) *
            Real.cos (Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) + 1))) ∧
        (∀ j : Fin r, ∀ k : ℕ, k + r ≤ 2 * j.val →
          2 * Real.sqrt (((k : ℝ) + 1) * ((n : ℝ) - 1 - (k : ℝ))) *
            Real.cos (Real.pi * ((r : ℝ) - (j.val : ℝ)) / ((r : ℝ) - (k : ℝ) + 1)) ≤
              eig n r j)) ∧
      (∀ (s : ℕ), 1 ≤ s →
        ∀ (r : ℕ → ℕ) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) (1 / 2) →
          (∀ᶠ n in atTop, 2 * s ≤ r n ∧ 1 < r n ∧ 2 * r n ≤ n) →
          Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 γ) →
          Tendsto
            (fun n => if h : r n - s < r n then eig n (r n) ⟨r n - s, h⟩ / n else 0)
            atTop (𝓝 (2 * Real.sqrt (γ * (1 - γ))))) := by sorry

end OMA.S_mo_255146_c3
