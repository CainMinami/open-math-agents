-- corrects: mo-301711-c2
import Mathlib

/-!
For the implication in https://mathoverflow.net/questions/301711, the exponent
may be any real number. The positive-exponent restriction in mo-301711-c2
leaves out the bounded case and the decaying cases. The exact range for
which the implication holds for every unimodular sequence is `1 ≤ A`.
The proof uses the power-series summation by parts identity from mo-301711-c2.
-/

namespace OMA.S_mo_301711_c3

noncomputable def laplace (a : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))

noncomputable def sums (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem main : ∀ A : ℝ,
    (∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (laplace a)
        (fun y : ℝ => y ^ (-A)) →
      Asymptotics.IsBigO Filter.atTop (sums a) (fun x : ℝ => x ^ A)) ↔ 1 ≤ A := by
  sorry

end OMA.S_mo_301711_c3
