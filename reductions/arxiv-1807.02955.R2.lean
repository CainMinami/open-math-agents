import OMAStatements.S_arxiv_1807_02955
import Mathlib

/-!
# Lower-Bound and Upper-Bound Split of Irrationality Measure of Pi (arxiv-1807.02955)

Splits `irrationalityMeasure Real.pi = 2` into the classical Dirichlet lower bound
`2 ≤ irrationalityMeasure Real.pi` and the open upper bound `irrationalityMeasure Real.pi ≤ 2`.
-/

namespace OMA.R_arxiv_1807_02955_R2

open OMA.S_arxiv_1807_02955

/-- Dirichlet lower bound `2 ≤ irrationalityMeasure Real.pi`. -/
def H1 : Prop :=
  2 ≤ irrationalityMeasure Real.pi

/-- Sharp upper bound `irrationalityMeasure Real.pi ≤ 2`. -/
def H2 : Prop :=
  irrationalityMeasure Real.pi ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_02955.main := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_arxiv_1807_02955_R2
