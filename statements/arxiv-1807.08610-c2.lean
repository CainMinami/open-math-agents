-- corrects: arxiv-1807.08610
import Mathlib

/-!
The non-symmetric Join-the-Shortest-Queue model with two servers, https://arxiv.org/abs/1807.08610
Credit: @pankajarm
K. Raschel and A. Trotignon, On walks avoiding a quadrant, mention this model as still open. Partial answer: customers arrive at
rate `l` and join the shorter of two queues served at rates `m₁`, `m₂`, possibly unequal (ties go to queue 1 with probability `p`).
Every stationary law `π` forces `l < m₁ + m₂`; the law of the total number of customers satisfies an exact one-step recursion with two
boundary terms; the total is at least `n` with probability at least `(l / (m₁ + m₂))ⁿ`; and the idle probabilities satisfy
`m₁ P(queue 1 empty) + m₂ P(queue 2 empty) = m₁ + m₂ - l`. A stationary law exists if `l < m₁` and `l < m₂`.
An explicit formula for `π`, which is the open problem, and existence in the remaining range `l < m₁ + m₂` are not covered here.
-/

namespace OMA.S_arxiv_1807_08610_c2

/-- The probability that a customer who finds queue lengths `i`, `j` joins queue 1. -/
noncomputable def join (p : ℝ) (i j : ℕ) : ℝ := if i < j then 1 else if j < i then 0 else p

/-- The rate of leaving the state `(i, j)`. -/
noncomputable def outRate (l m₁ m₂ : ℝ) (i j : ℕ) : ℝ := l + (if 0 < i then m₁ else 0) + (if 0 < j then m₂ else 0)

/-- The probability flow into the state `(i, j)`: arrivals to queue 1, arrivals to queue 2, and departures. -/
noncomputable def inflow (l m₁ m₂ p : ℝ) (π : ℕ × ℕ → ℝ) (i j : ℕ) : ℝ :=
  l * (if 0 < i then join p (i - 1) j * π (i - 1, j) else 0) +
  l * (if 0 < j then (1 - join p i (j - 1)) * π (i, j - 1) else 0) +
  m₁ * π (i + 1, j) + m₂ * π (i, j + 1)

/-- `π` is a probability law on pairs of queue lengths that satisfies all balance equations. -/
def IsStationary (l m₁ m₂ p : ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ HasSum π 1 ∧ ∀ i j, outRate l m₁ m₂ i j * π (i, j) = inflow l m₁ m₂ p π i j

/-- The probability that `n` customers are present in total. -/
noncomputable def total (π : ℕ × ℕ → ℝ) (n : ℕ) : ℝ := ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, π s

theorem main : ∀ l m₁ m₂ p : ℝ, 0 < l → 0 < m₁ → 0 < m₂ → 0 ≤ p → p ≤ 1 →
    (∀ π, IsStationary l m₁ m₂ p π →
      l < m₁ + m₂ ∧
      (∀ n, (m₁ + m₂) * total π (n + 1) = l * total π n + m₁ * π (0, n + 1) + m₂ * π (n + 1, 0)) ∧
      (∀ n, (l / (m₁ + m₂)) ^ n ≤ 1 - ∑ k ∈ Finset.range n, total π k) ∧
      m₁ * ∑' j, π (0, j) + m₂ * ∑' i, π (i, 0) = m₁ + m₂ - l) ∧
    (l < m₁ → l < m₂ → ∃ π, IsStationary l m₁ m₂ p π) := by sorry

end OMA.S_arxiv_1807_08610_c2
