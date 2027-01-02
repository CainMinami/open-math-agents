-- corrects: arxiv-2302.01156
import Mathlib

/-!
Local covariance of band-limited spherical waves: shrinking against linear windows, https://arxiv.org/abs/2302.01156
(Anna Paola Todino, *No smooth Phase Transition for the Nodal Length of Band-limited Spherical Random Fields*)
Credit: @pankajarm

Background result on the covariance behind the question; no variance of a nodal length is computed here.
The unit variance field with frequencies in `[a, n]` has covariance `bandCov a n θ`, the average of the Legendre functions
`P_l(cos θ)` with weights `2l+1`. `P_l(cos θ)` is given by Laplace's first integral. `main` proves: (1) the band covariance
differs from the single frequency covariance `P_n(cos θ)` by at most `(n-a)|θ|`; (2) hence, if the window is
sublinear (`a/n → 1`), both agree in the limit at the wavelength scale `θ = ψ/n`, uniformly for bounded `ψ`; (3) the
mean Laplace eigenvalue over the window is `((n+1)²+a²-1)/2`, and relative to `n(n+1)` it tends to `(1+c²)/2` if `a/n → c`,
which is `1` exactly for sublinear windows (`c = 1`). How the nodal length variance behaves for linear windows is not treated.
-/

namespace OMA.S_arxiv_2302_01156_c2

open Filter

/-- `P_l(cos θ)`, by Laplace's integral `(1/π) ∫₀^π (cos θ + i sin θ cos φ)^l dφ`. -/
noncomputable def legendreCos (l : ℕ) (θ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos φ : ℝ)) ^ l).re

/-- Covariance at angle `θ` of the unit variance field with frequencies `a ≤ l ≤ n`. -/
noncomputable def bandCov (a n : ℕ) (θ : ℝ) : ℝ :=
  (∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) * legendreCos l θ) / ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1)

/-- Mean of the Laplace eigenvalue `l(l+1)` over the window, with multiplicity `2l+1`. -/
noncomputable def meanEigenvalue (a n : ℕ) : ℝ :=
  (∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1) * (l * (l + 1))) / ∑ l ∈ Finset.Icc a n, (2 * (l : ℝ) + 1)

theorem main :
    (∀ (a n : ℕ) (θ : ℝ), a ≤ n → |bandCov a n θ - legendreCos n θ| ≤ ((n : ℝ) - a) * |θ|) ∧
    (∀ a n : ℕ → ℕ, (∀ k, a k ≤ n k) → Tendsto n atTop atTop →
      Tendsto (fun k => (a k : ℝ) / n k) atTop (nhds 1) →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ ψ : ℝ, |ψ| ≤ C →
        |bandCov (a k) (n k) (ψ / n k) - legendreCos (n k) (ψ / n k)| ≤ ε) ∧
    (∀ a n : ℕ, a ≤ n → meanEigenvalue a n = (((n : ℝ) + 1) ^ 2 + (a : ℝ) ^ 2 - 1) / 2) ∧
    (∀ (a n : ℕ → ℕ) (c : ℝ), (∀ k, a k ≤ n k) → Tendsto n atTop atTop →
      Tendsto (fun k => (a k : ℝ) / n k) atTop (nhds c) →
      Tendsto (fun k => meanEigenvalue (a k) (n k) / ((n k : ℝ) * (n k + 1))) atTop (nhds ((1 + c ^ 2) / 2)) ∧
        ((1 + c ^ 2) / 2 = 1 ↔ c = 1)) := by sorry

end OMA.S_arxiv_2302_01156_c2
