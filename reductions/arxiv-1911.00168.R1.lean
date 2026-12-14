import OMAStatements.S_arxiv_1911_00168

/-!
Reduction R1 for `arxiv-1911.00168`.

Splits the radical-LCM asymptotic for irreducible integer polynomials `f` of degree `≥ 2` into:
* `H1`: irreducible quadratic polynomials (`f.natDegree = 2`);
* `H2`: irreducible polynomials of degree `≥ 3`.
-/

namespace OMA.R_arxiv_1911_00168_R1

open Polynomial OMA.S_arxiv_1911_00168

/-- Radical-LCM asymptotic for irreducible quadratic integer polynomials (`deg = 2`). -/
def H1 : Prop :=
  ∀ f : ℤ[X], f.natDegree = 2 →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => Real.log (rad (lcmValues f N) : ℝ))
      (fun N : ℕ => ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

/-- Radical-LCM asymptotic for irreducible integer polynomials of degree `≥ 3`. -/
def H2 : Prop :=
  ∀ f : ℤ[X], 3 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => Real.log (rad (lcmValues f N) : ℝ))
      (fun N : ℕ => ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1911_00168.main := by
  intro h1 h2 f hdeg hirr
  by_cases h2d : f.natDegree = 2
  · exact h1 f h2d hirr
  · exact h2 f (by omega) hirr

end OMA.R_arxiv_1911_00168_R1
