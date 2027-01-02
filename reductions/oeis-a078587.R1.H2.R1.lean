import OMAReductions.R_oeis_a078587_R1

/-!
# Reduction oeis-a078587.R1.H2.R1

Structural split of `oeis-a078587.R1.H2` by the residue of the odd prime `n` modulo 4:
`H1` is the case `n % 4 = 1` and `H2` the case `n % 4 = 3`. A prime `n ≥ 4` is odd, so the
two cases are exhaustive.
-/

namespace OMA.R_oeis_a078587_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Prime midpoints congruent to 1 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n.Prime → n % 4 = 1 →
  ∃ k : ℕ, 0 < k ∧ k + 2 ≤ n ∧ Ω (n ^ 2 - k ^ 2) ≤ 2

/-- Prime midpoints congruent to 3 modulo 4. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n.Prime → n % 4 = 3 →
  ∃ k : ℕ, 0 < k ∧ k + 2 ≤ n ∧ Ω (n ^ 2 - k ^ 2) ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a078587_R1.H2 := by
  intro h1 h2 n hn hp
  rcases hp.eq_two_or_odd with h | h
  · omega
  · rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h4 | h4
    · exact h1 n hn hp h4
    · exact h2 n hn hp h4

end OMA.R_oeis_a078587_R1_H2_R1
