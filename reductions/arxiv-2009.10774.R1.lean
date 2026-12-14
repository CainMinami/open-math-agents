import OMAStatements.S_arxiv_2009_10774

/-!
# Upper-Bound vs. Linear-Independence Reduction for `arxiv-2009.10774`

Separates Xu–Zhao's dimension conjecture `Module.finrank ℚ (weightSpace w) = expectedDimension w`
for alternating multiple T-values (`w ≥ 1`) into:
- `H1`: upper bound `Module.finrank ℚ (weightSpace w) ≤ expectedDimension w` (algebraic and
  duality spanning relations),
- `H2`: lower bound `expectedDimension w ≤ Module.finrank ℚ (weightSpace w)` (`ℚ`-linear
  independence / transcendence).
-/

open OMA.S_arxiv_2009_10774

namespace OMA.R_arxiv_2009_10774_R1

/-- Upper bound: the weight-`w` space of alternating multiple T-values has `ℚ`-dimension at
most `expectedDimension w`. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 ≤ w → Module.finrank ℚ (weightSpace w) ≤ expectedDimension w

/-- Lower bound: the weight-`w` space of alternating multiple T-values has `ℚ`-dimension at
least `expectedDimension w`. -/
def H2 : Prop :=
  ∀ w : ℕ, 1 ≤ w → expectedDimension w ≤ Module.finrank ℚ (weightSpace w)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_10774.main := by
  intro h1 h2 w hw
  exact le_antisymm (h1 w hw) (h2 w hw)

end OMA.R_arxiv_2009_10774_R1
