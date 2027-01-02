import OMAStatements.S_oeis_a111671

-- Reduction oeis-a111671.R1 of A111671: Smallest prime p > 3 such that p-1 has a prime factor > (p-1)^(n/(n+1)).
-- Credit: @thewalkingperson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a111671_R1

open OMA.S_oeis_a111671

/-- Every term is a safe prime: (a n - 1) / 2 is prime. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ((a n - 1) / 2).Prime

/-- The ratio a(n+1)/a(n) tends to 2. -/
def H2 : Prop := Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111671.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a111671_R1
