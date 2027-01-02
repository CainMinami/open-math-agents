-- corrects: arxiv-2102.13069
import Mathlib

/-!
# First moment of the symmetric binary perceptron partition function

Source: https://arxiv.org/abs/2102.13069
Credit: @pankajarm; Emmanuel Abbe, Shuangping Li and Allan Sly (the paper), who normalise `Z` by `E Z`.

Background result, for the finite model with Rademacher (`±1`) disorder as in the parent file. For every
`m, n, κ`: each fixed sign vector `x` is a solution for exactly `R^m` of the `2^(mn)` matrices, where `R` is the
number of rows `r` with `|∑ᵢ rᵢ| ≤ κ √n`, and hence `∑_G Z(G) = 2^n R^m`, i.e. `E Z = 2^n (R / 2^n)^m`.
The paper's theorems (lognormal limit of `Z / E Z`, contiguity) are not restated here, and Gaussian
disorder is not covered.
-/

namespace OMA.S_arxiv_2102_13069_c2

abbrev SignVector (n : ℕ) := Fin n → Bool
abbrev SignMatrix (m n : ℕ) := Fin m → SignVector n

def sign (b : Bool) : ℝ := if b then 1 else -1

def satisfies {m n : ℕ} (κ : ℝ) (G : SignMatrix m n) (x : SignVector n) : Prop :=
  ∀ j : Fin m, |∑ i : Fin n, sign (G j i) * sign (x i)| ≤ κ * Real.sqrt n

/-- `Z(G)`, the number of solutions. -/
noncomputable def partitionCount {m n : ℕ} (κ : ℝ) (G : SignMatrix m n) : ℕ := by
  classical
  exact (Finset.univ.filter (satisfies κ G)).card

/-- `R`, the number of rows `r` with `|∑ᵢ rᵢ| ≤ κ √n`. -/
noncomputable def rowCount (n : ℕ) (κ : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun r : SignVector n => |∑ i : Fin n, sign (r i)| ≤ κ * Real.sqrt n)).card

theorem main : ∀ (m n : ℕ) (κ : ℝ),
    (∀ x : SignVector n, ∀ _ : DecidablePred (fun G : SignMatrix m n => satisfies κ G x),
      (Finset.univ.filter (fun G : SignMatrix m n => satisfies κ G x)).card = rowCount n κ ^ m) ∧
    (∑ G : SignMatrix m n, (partitionCount κ G : ℝ)) = 2 ^ n * (rowCount n κ : ℝ) ^ m := by
  sorry

end OMA.S_arxiv_2102_13069_c2
