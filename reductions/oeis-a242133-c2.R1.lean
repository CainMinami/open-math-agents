import OMAStatements.S_oeis_a242133_c2
import Mathlib

/-!
# Reduction oeis-a242133-c2.R1

The two claims of the page are independent and are separated. `H1` is the pointwise claim: for
every `n ≥ 1` an admissible `k < 10 n` exists (a prior search found one for every `n ≤ 500`).
`H2` is the averaged claim: the mean of `a(n) / n` tends to `1`. Neither implies the other.
-/

namespace OMA.R_oeis_a242133_c2_R1

open OMA.S_oeis_a242133_c2

/-- `a(n)` exists and is less than `10 n` for every `n ≥ 1`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, k < 10 * n ∧ Admissible n k

/-- The mean of `a(n) / n` over `1 ≤ n ≤ N` tends to `1`. -/
def H2 : Prop :=
  Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / (n : ℝ)) / (N : ℝ))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242133_c2.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a242133_c2_R1
