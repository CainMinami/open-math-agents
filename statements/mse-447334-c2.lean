-- corrects: mse-447334
import Mathlib

/-!
Alex Ravsky, https://math.stackexchange.com/questions/447334
We give quantitative asymptotic bounds in inverse form. The first gives
d(n) = O(log n / log log n), uniformly in the second endpoint.
The second gives d(n) ≥ c sqrt(log n / log log n) infinitely often,
with a witness at every sufficiently large window scale. These bounds
do not claim a matching order. The counting argument for the upper
bound follows Cameron-Lyons in open-math-agents issue 198454.
-/
namespace OMA.S_mse_447334_c2

def Good (n e : ℕ) : Prop :=
  ∀ n' ≥ n, ∃ p p' : ℕ, 0 < p ∧ 0 < p' ∧ n - e ≤ p ∧ p ≤ n ∧ n' - e ≤ p' ∧ p' ≤ n' ∧
    Nat.Coprime p p'

noncomputable def d (n : ℕ) : ℕ := sInf {e : ℕ | Good n e}

theorem main : ∀ m : ℕ, 1000 ≤ m →
    (∀ n : ℕ, 1 ≤ n → n ^ 10 < m ^ m → d n ≤ m) ∧
    (∃ n : ℕ, m ≤ n ∧ n ≤ (m ^ 4) ^ (m ^ 2 + 1) ∧ m ≤ d n) := by sorry

end OMA.S_mse_447334_c2
