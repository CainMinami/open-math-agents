-- corrects: mo-258257
import Mathlib

/-!
MathOverflow 258257 (HolyMonk). Does increasing lag-one Pearson correlation
increase the variance of the number of exceedances, or equivalently the sum
of their pairwise covariances? We compare chains with the same steady-state
law, so the marginal contributions are fixed. A counterexample in the finite
Markov case also refutes the conjecture for general ergodic positive processes.

States are numbered from 0 and have positive values 1,...,k. Primitivity
of a finite stochastic matrix expresses irreducibility and aperiodicity,
and finite irreducible chains are positive recurrent. Times start at 0.
-/

namespace OMA.S_mo_258257_c2

variable {k : ℕ}

def StationaryChain (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ a b, 0 ≤ P a b) ∧ (∀ a, ∑ b, P a b = 1) ∧
  (∃ t : ℕ, 0 < t ∧ ∀ a b, 0 < (P ^ t) a b) ∧
  (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧ ∀ b, ∑ a, π a * P a b = π b

def value (a : Fin k) : ℝ := (a.val : ℝ) + 1

def mean (π : Fin k → ℝ) : ℝ := ∑ a, π a * value a

def stateVar (π : Fin k → ℝ) : ℝ :=
  (∑ a, π a * value a ^ 2) - mean π ^ 2

noncomputable def corr (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ((∑ a, ∑ b, π a * P a b * (value a * value b)) - mean π ^ 2) / stateVar π

noncomputable def tailProb (π : Fin k → ℝ) (i : ℝ) : ℝ :=
  ∑ a, if i < value a then π a else 0

/-- The stationary joint law at lag d has mass π a times (P ^ d) a b. -/
noncomputable def hitCov (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (d : ℕ) (i j : ℝ) : ℝ :=
  (∑ a, ∑ b, if i < value a ∧ j < value b then π a * (P ^ d) a b else 0) -
    tailProb π i * tailProb π j

noncomputable def covSum (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    {N : ℕ} (i : Fin N → ℝ) : ℝ :=
  ∑ n, ∑ m, if n < m then hitCov π P (m.val - n.val) (i n) (i m) else 0

/-- Var(∑ₙ 1{Xₙ > iₙ}) by the variance expansion in the question. -/
noncomputable def countVar (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    {N : ℕ} (i : Fin N → ℝ) : ℝ :=
  (∑ n, tailProb π (i n) * (1 - tailProb π (i n))) + 2 * covSum π P i

theorem main :
    ∀ (k : ℕ) (π : Fin k → ℝ) (P Q : Matrix (Fin k) (Fin k) ℝ),
      StationaryChain π P → StationaryChain π Q → 0 < stateVar π →
      0 < corr π P → corr π P < corr π Q →
      ∀ (N : ℕ) (i : Fin N → ℝ),
        countVar π P i ≤ countVar π Q i ∧ covSum π P i ≤ covSum π Q i := by
  sorry

end OMA.S_mo_258257_c2
