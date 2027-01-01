-- corrects: mo-351757
import Mathlib

/-!
Smooth integers with lower bound on ω(n), https://mathoverflow.net/questions/351757
Credit: @pankajarm
Exact support of the joint count: some n ≤ x has all prime factors in (c, b) and at least d distinct
prime factors iff some d distinct primes in (c, b) have product ≤ x. So the joint set is empty exactly
when every choice of d distinct primes in (c, b) has product > x.
This is a partial answer: it settles when the joint count is nonzero; its size or distribution is not covered.
-/

namespace OMA.S_mo_351757_c2

/-- Number of n in [1, x] with every prime factor in (c, b) and at least d distinct prime factors. -/
noncomputable def bandCount (x : ℕ) (b c : ℝ) (d : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun n =>
    (∀ p : ℕ, p ∈ n.primeFactors → c < (p : ℝ) ∧ (p : ℝ) < b) ∧ d ≤ n.primeFactors.card).card

theorem main : ∀ (x : ℕ) (b c : ℝ) (d : ℕ),
    0 < bandCount x b c d ↔
      ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ c < (p : ℝ) ∧ (p : ℝ) < b) ∧ S.card = d ∧
        ∏ p ∈ S, p ≤ x := by sorry

end OMA.S_mo_351757_c2
