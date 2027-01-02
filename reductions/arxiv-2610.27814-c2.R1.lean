import OMAStatements.S_arxiv_2610_27814_c2

-- Reduction arxiv-2610.27814-c2.R1 of The Dimension Landscape of Bivariate $C^2$ Splines
-- Credit: @adavidzh

namespace OMA.R_arxiv_2610_27814_c2_R1
open OMA.S_arxiv_2610_27814_c2
open MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (T : Finset (Finset Pt)), T.Nonempty → IsTriangulatedDisk T →
    (Module.finrank ℝ (Submodule.span ℝ (splines T)) : ℤ) =
      28 + 8 * ((interiorVertices T).ncard : ℤ) + 10 * (((boundaryVertices T).ncard : ℤ) - 3) +
        (N T 3 : ℤ) + 3 * (N T 2 : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (T : Finset (Finset Pt)), ¬ T.Nonempty → IsTriangulatedDisk T →
    (Module.finrank ℝ (Submodule.span ℝ (splines T)) : ℤ) =
      28 + 8 * ((interiorVertices T).ncard : ℤ) + 10 * (((boundaryVertices T).ncard : ℤ) - 3) +
        (N T 3 : ℤ) + 3 * (N T 2 : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2610_27814_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro T
  by_cases hc : T.Nonempty
  · exact @h1 T hc
  · exact @h2 T hc

end OMA.R_arxiv_2610_27814_c2_R1
