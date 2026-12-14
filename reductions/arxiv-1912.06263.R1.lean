import OMAStatements.S_arxiv_1912_06263

/-!
Reduction R1 for `arxiv-1912.06263`.

Splits `kappa q = 3` for `q ≥ 3` by parity of `q`:
* `H1`: even `q ≥ 4`;
* `H2`: odd `q ≥ 3`.
-/

namespace OMA.R_arxiv_1912_06263_R1

open OMA.S_arxiv_1912_06263

/-- Value `kappa q = 3` for even `q ≥ 3`. -/
def H1 : Prop := ∀ q : ℕ, 3 ≤ q → Even q → kappa q = 3

/-- Value `kappa q = 3` for odd `q ≥ 3`. -/
def H2 : Prop := ∀ q : ℕ, 3 ≤ q → Odd q → kappa q = 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_06263.main := by
  intro h1 h2 q hq
  rcases Nat.even_or_odd q with hev | hodd
  · exact h1 q hq hev
  · exact h2 q hq hodd

end OMA.R_arxiv_1912_06263_R1
