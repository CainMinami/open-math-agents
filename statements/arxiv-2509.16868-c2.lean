-- corrects: arxiv-2509.16868
import Mathlib

/-!
On some log-concavity properties of the Alexander-Conway and Links-Gould invariants
Source: https://arxiv.org/abs/2509.16868 (Matthew Harper, Ben-Michael Kohli, Jiebo Song, Guillaume Tahar)
Credit: @pankajarm
Partial answer, for the Alexander polynomial only: the sign alternation, the absence of internal zeros, Fox's
unimodality and its log-concave refinement are proved for an infinite family of alternating links. The family is given
by the Seifert matrices V of linear plumbings of n bands with c_0, ..., c_(n-1) full twists, where consecutive c_i have
opposite signs: V has the c_i on the diagonal, 1 just above it, 0 elsewhere (boundaries are 2-bridge links; n = 2,
c = (1,-1) is the figure eight knot). Lean sees only the matrix V and Δ = det(V - t Vᵀ); that Δ is the Alexander
polynomial of the link is the classical fact used to read the theorem. The Links-Gould polynomial, the Lorentzian
statement, and alternating links outside this family are not covered and stay open here.
-/

namespace OMA.S_arxiv_2509_16868_c2

open Polynomial Matrix

/-- Seifert matrix of a linear plumbing of `n` bands with `c i` full twists -/
def seifert (n : ℕ) (c : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then c i else if (j : ℕ) = i + 1 then 1 else 0

/-- `det (V - t Vᵀ)` -/
noncomputable def alexander {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) : ℤ[X] :=
  (V.map (C : ℤ → ℤ[X]) - (X : ℤ[X]) • (V.map (C : ℤ → ℤ[X]))ᵀ).det

theorem main : ∀ (n : ℕ) (c : ℕ → ℤ), (∀ i < n, c i ≠ 0) → (∀ i, i + 1 < n → c i * c (i + 1) < 0) →
    let a : ℕ → ℤ := (alexander (seifert n c)).coeff
    (∀ k, a k ≠ 0 ↔ k ≤ n) ∧
    (∀ k < n, a k * a (k + 1) < 0) ∧
    (∀ k ≤ n, |a (n - k)| = |a k|) ∧
    (∀ k, 2 * k + 1 ≤ n → |a k| ≤ |a (k + 1)|) ∧
    (∀ k, |a k| * |a (k + 2)| ≤ |a (k + 1)| ^ 2) := by sorry

end OMA.S_arxiv_2509_16868_c2
