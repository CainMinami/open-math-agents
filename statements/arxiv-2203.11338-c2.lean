-- corrects: arxiv-2203.11338
import Mathlib

/-!
Fast Toeplitz eigenvalue computations, joining interpolation-extrapolation matrix-less algorithms and simple-loop
conjectures: the preconditioned setting, https://arxiv.org/abs/2203.11338
Manuel Bogoya, Stefano Serra-Capizzano, Paris Vassalos

Question (Conjecture 1.2): for even l, g with g > 0 on (0, π) and f = l / g increasing on (0, π), the eigenvalues of
T_n(g)⁻¹ T_n(l) are f(s_{j,n}) with s_{j,n} = θ_{j,n} + Σ_{k=1}^K ρ_k(θ_{j,n}) h^k + E_{j,n,K}, where h = 1/(n+1),
θ_{j,n} = jπh, the ρ_k are continuous and the error is O(h^{K+1}).

Partial answer: `main` treats the trigonometric symbols of degree at most one, l(x) = a + b cos x and
g(x) = c + d cos x with g > 0 on (0, π).
(1) For every n ≥ 1, det T_n(g) ≠ 0 and det(T_n(l) - r T_n(g)) = det T_n(g) · ∏_j (f(θ_{j,n}) - r), so the
eigenvalues of T_n(g)⁻¹ T_n(l), with multiplicity, are exactly the samples f(θ_{j,n}) (monotonicity is not needed).
(2) Hence for these symbols the expansion of the conjecture holds for every order K.
In this class all correction terms ρ_k can be taken to be 0. Symbols of higher degree, where the corrections do
not vanish in general, are not treated here.

Modelling: the symbols are even, so the Fourier coefficients are cosine integrals over [0, π].
The parent allowed discontinuous symbols and was refuted by a jump at n = 1. The class treated here is classical
(tridiagonal Toeplitz matrices are diagonalised by the sine transform).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_11338_c2
open Real Set

/-- The Toeplitz matrix `T_n(w)` of an even real symbol `w`. -/
noncomputable def toeplitz (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => (∫ x in 0..π, w x * cos (((j.val : ℝ) - k.val) * x)) / π

/-- The grid point `θ_{j,n} = jπ/(n+1)`, with `j = i + 1`. -/
noncomputable def grid (n : ℕ) (i : Fin n) : ℝ := π * (i.val + 1) / (n + 1)

/-- The conclusion of Conjecture 1.2 for the pair `l`, `g` at every order `K`. -/
def HasExpansion (l g : ℝ → ℝ) : Prop :=
  ∃ ρ : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (ρ k) (Ioo 0 π)) ∧ ∀ K : ℕ, ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∃ s : Fin n → ℝ, StrictMono s ∧ (∀ i, s i ∈ Ioo 0 π) ∧
      (toeplitz g n).det ≠ 0 ∧
      (∀ r : ℝ, (toeplitz l n - r • toeplitz g n).det =
        (toeplitz g n).det * ∏ i, (l (s i) / g (s i) - r)) ∧
      ∀ i, |s i - grid n i - ∑ k ∈ Finset.Icc 1 K, ρ k (grid n i) * (1 / (n + 1 : ℝ)) ^ k|
        ≤ C * (1 / (n + 1 : ℝ)) ^ (K + 1)

theorem main : ∀ (a b c d : ℝ), (∀ x ∈ Ioo 0 π, 0 < c + d * cos x) →
    (∀ n : ℕ, 0 < n →
      (toeplitz (fun x => c + d * cos x) n).det ≠ 0 ∧
      ∀ r : ℝ, (toeplitz (fun x => a + b * cos x) n - r • toeplitz (fun x => c + d * cos x) n).det =
        (toeplitz (fun x => c + d * cos x) n).det *
          ∏ i, ((a + b * cos (grid n i)) / (c + d * cos (grid n i)) - r)) ∧
    HasExpansion (fun x => a + b * cos x) (fun x => c + d * cos x) := by sorry

end OMA.S_arxiv_2203_11338_c2
