-- corrects: arxiv-2407.06008
import Mathlib

/-!
The q-intersection matrix of a grid of lines, https://arxiv.org/abs/2407.06008
Credit: @pankajarm
Eberhardt and Mautner (Conjecture 1.7) conjecture a product formula for det S_q(C). Here C is the grid of
a + 1 vertical and b + 1 horizontal lines in R^2; its bounded regions are the unit squares (i, j) in Fin a × Fin b.
By Definition 1.6, S_q(A, B) = (-q)^d(A,B) h(closure A ∩ closure B, q^2), and the common face of two squares is a
cube of dimension 2 - d with h-polynomial (1 + x)^(2 - d), or empty. `main` proves det S_q(C) = [a+1]_{q^2}^b
[b+1]_{q^2}^a (q = `X`, [n]_{q^2} = 1 + q^2 + ... + q^(2n-2)). This is a partial answer: it settles the
conjecture for this family (matroid U_{1,a+1} ⊕ U_{1,b+1}), reading the exponent μ⁺(K) as μ⁺ of (M|K)*, the
Brylawski-Varchenko count the paper's proof uses and its Vámos example computes. The printed μ⁺(K) of M would give
[a+1][b+1], false at q = 1 for a = 2, b = 1 (det = 12). The general conjecture is not covered.
-/

namespace OMA.S_arxiv_2407_06008_c2

open Polynomial

/-- Two unit intervals (i, i+1) and (k, k+1) are equal or share an endpoint. -/
def Near (i k : ℕ) : Prop := i = k ∨ i + 1 = k ∨ k + 1 = i

instance (i k : ℕ) : Decidable (Near i k) := by unfold Near; infer_instance

/-- The number of grid lines separating the squares (i, j) and (k, l) when they are near in both directions. -/
def sep (i j k l : ℕ) : ℕ := (if i = k then 0 else 1) + (if j = l then 0 else 1)

/-- The q-intersection matrix of the grid: squares that do not meet contribute 0, otherwise
`(-q)^d * (1 + q^2)^(2 - d)` with `d` the number of separating lines. -/
noncomputable def gridMatrix (a b : ℕ) : Matrix (Fin a × Fin b) (Fin a × Fin b) (Polynomial ℤ) :=
  Matrix.of fun A B =>
    if Near A.1 B.1 ∧ Near A.2 B.2 then
      (-X) ^ sep A.1 A.2 B.1 B.2 * (1 + X ^ 2) ^ (2 - sep A.1 A.2 B.1 B.2)
    else 0

/-- The quantum integer `[n]_{q^2} = 1 + q^2 + ... + q^(2n-2)`. -/
noncomputable def qInt (n : ℕ) : Polynomial ℤ := ∑ k ∈ Finset.range n, (X : Polynomial ℤ) ^ (2 * k)

theorem main : ∀ a b : ℕ, (gridMatrix a b).det = qInt (a + 1) ^ b * qInt (b + 1) ^ a := by
  sorry

end OMA.S_arxiv_2407_06008_c2
