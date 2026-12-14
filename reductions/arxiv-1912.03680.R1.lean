import OMAStatements.S_arxiv_1912_03680

/-!
Reduction R1 for `arxiv-1912.03680`.

Splits log-concavity of the hexagonal-system sextet/matching sequence `s H k` by parity of `k`:
* `H1`: even indices `k`;
* `H2`: odd indices `k`.
-/

namespace OMA.R_arxiv_1912_03680_R1

open OMA.S_arxiv_1912_03680

/-- Log-concavity `s H k * s H (k + 2) ≤ s H (k + 1) ^ 2` for even `k`. -/
def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H →
    ∀ k : ℕ, Even k → s H k * s H (k + 2) ≤ s H (k + 1) ^ 2

/-- Log-concavity `s H k * s H (k + 2) ≤ s H (k + 1) ^ 2` for odd `k`. -/
def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsHexagonalSystem H →
    ∀ k : ℕ, Odd k → s H k * s H (k + 2) ≤ s H (k + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_03680.main := by
  intro h1 h2 H hhex k
  rcases Nat.even_or_odd k with hev | hodd
  · exact h1 H hhex k hev
  · exact h2 H hhex k hodd

end OMA.R_arxiv_1912_03680_R1
