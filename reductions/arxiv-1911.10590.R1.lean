import OMAStatements.S_arxiv_1911_10590

/-!
Reduction R1 for `arxiv-1911.10590`.

Splits Lehmer's lower bound `L ≤ τ` for Salem numbers `τ` at the threshold `τ = 2`:
* `H1`: small Salem numbers `τ ≤ 2` (the critical compact range);
* `H2`: large Salem numbers `2 < τ`.
-/

namespace OMA.R_arxiv_1911_10590_R1

open OMA.S_arxiv_1911_10590

/-- Lehmer's lower bound for small Salem numbers `τ ≤ 2`. -/
def H1 : Prop :=
  ∀ L : ℝ, 1 < L → Polynomial.aeval L lehmerPoly = 0 →
    ∀ τ : ℝ, IsSalem τ → τ ≤ 2 → L ≤ τ

/-- Lehmer's lower bound for large Salem numbers `2 < τ`. -/
def H2 : Prop :=
  ∀ L : ℝ, 1 < L → Polynomial.aeval L lehmerPoly = 0 →
    ∀ τ : ℝ, IsSalem τ → 2 < τ → L ≤ τ

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_10590.main := by
  intro h1 h2 L hL hroot τ hsal
  rcases le_or_gt τ 2 with hle | hgt
  · exact h1 L hL hroot τ hsal hle
  · exact h2 L hL hroot τ hsal hgt

end OMA.R_arxiv_1911_10590_R1
