-- corrects: mo-507023-c2
import Mathlib

/-!
# Tighter bounds on the Expectation of a Supremum over all Markov Kernels

Source: https://mathoverflow.net/questions/507023

For a finite alphabet of size `q ≥ 2` and positive lengths `m, n`, each starting word
`x ∈ A^m` is assigned an independent uniformly random target word `Y_x ∈ A^n`, and
`expectedScore q m n` is the expectation of the supremum over all order-`m` Markov
kernels of the average probability of emitting `Y_x` from `x`.

The definitions `Word`, `Targets`, `Kernel`, `shift`, `pathProb`, `kernelScore`,
`optimalScore`, and `expectedScore` are retained from `mo-507023-c2`, which fixed the
independent-target distribution issue of `mo-507023` and established the uniform
`O(1/n)` upper bound together with a corollary `b + ρ^n` where `ρ` depends on `b > 0`.
However, `mo-507023-c2` did not settle the main question of MathOverflow 507023, namely
whether `limsup_{m → ∞} expectedScore q m n` admits an upper bound decaying
exponentially in `n`.

This edition settles that question in the negative while retaining the `O(1/n)` upper
bound: for every `q ≥ 2` and every `n ≥ 1`, `expectedScore q m n` is bounded below by
`1 / n^2 - q^(n - 1) / q^m` for all `m`, so `liminf_{m → ∞} expectedScore q m n ≥ 1 / n^2`,
and consequently no exponential upper bound `C * ρ^n` (`0 ≤ ρ < 1`) holds for
`limsup_{m → ∞} expectedScore q m n` even for sufficiently large `n`.
-/

namespace OMA.S_mo_507023_c3

abbrev Word (q k : ℕ) := Fin k → Fin q

abbrev Targets (q m n : ℕ) := Word q m → Word q n

/-- A transition row for each length-`m` context. -/
structure Kernel (q m : ℕ) where
  prob : Word q m → Fin q → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  row_sum : ∀ x, ∑ a, prob x a = 1

/-- Append a letter and keep the last `m` letters. -/
def shift {q m : ℕ} (x : Word q m) (a : Fin q) : Word q m := fun i ↦
  if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else a

/-- Probability that the next `n` emissions from `x` equal `y` under kernel `P`. -/
noncomputable def pathProb {q m : ℕ} (P : Kernel q m) :
    {n : ℕ} → Word q m → Word q n → ℝ
  | 0, _, _ => 1
  | n + 1, x, y => P.prob x (y 0) * pathProb P (n := n) (shift x (y 0)) (Fin.tail y)

/-- Average success probability over all length-`m` starting contexts. -/
noncomputable def kernelScore {q m n : ℕ} (P : Kernel q m) (Y : Targets q m n) : ℝ :=
  (∑ x, pathProb P x (Y x)) / (Fintype.card (Word q m) : ℝ)

/-- Best achievable score for a given target assignment `Y`. -/
noncomputable def optimalScore {q m n : ℕ} (Y : Targets q m n) : ℝ :=
  ⨆ P : Kernel q m, kernelScore P Y

/-- Expectation of `optimalScore Y` under independent uniform targets `Y_x ∈ A^n`. -/
noncomputable def expectedScore (q m n : ℕ) : ℝ :=
  (∑ Y : Targets q m n, optimalScore Y) / (Fintype.card (Targets q m n) : ℝ)

theorem main :
    ∀ q : ℕ, 2 ≤ q →
      (∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, (n : ℝ) * expectedScore q m n ≤ K) ∧
      (∀ m n : ℕ, 1 ≤ n →
        1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m ≤ expectedScore q m n) ∧
      (¬ ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N : ℕ,
        ∀ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M,
          expectedScore q m n ≤ C * ρ ^ n + ε) := by
  sorry

end OMA.S_mo_507023_c3
