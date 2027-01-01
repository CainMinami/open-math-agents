import OMAStatements.S_erdos_879

-- Reduction erdos-879.R1 of Erdős Problem 879
-- Credit: @joseantoniovegaruiz2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_erdos_879_R1

open OMA.S_erdos_879
open Filter

-- Analytic step: assign to every prime p with p ^ 2 < n a prime partner q p,
-- either q p = p or sqrt n < q p, with p * q p <= n and injective on these primes.
-- The total deficit measured against H(n) is negligible compared with n ^ (1 + ε).
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ q : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → p * p < n →
        (q p).Prime ∧ p * q p ≤ n ∧ (q p = p ∨ Nat.sqrt n < q p)) ∧
      (∀ p p' : ℕ, p.Prime → p * p < n → p'.Prime → p' * p' < n →
        q p = q p' → p = p') ∧
      (n : ℝ) +
        ∑ p ∈ (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n),
          (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
            else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ))
        < (n : ℝ) ^ (1 + ε)

-- Combinatorial step: any such partner assignment yields an admissible set whose sum
-- is at least H(n) minus n and the total deficit.
def H2 : Prop :=
  ∀ (n : ℕ) (q : ℕ → ℕ),
    (∀ p : ℕ, p.Prime → p * p < n →
      (q p).Prime ∧ p * q p ≤ n ∧ (q p = p ∨ Nat.sqrt n < q p)) →
    (∀ p p' : ℕ, p.Prime → p * p < n → p'.Prime → p' * p' < n →
      q p = q p' → p = p') →
    (H n : ℝ) -
      ((n : ℝ) +
        ∑ p ∈ (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n),
          (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
            else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ)))
      ≤ (G n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_879.main := by
  intro h1 h2 ε hε
  filter_upwards [h1 ε hε] with n hn
  rcases hn with ⟨q, hgood, hinj, hD⟩
  have hG := h2 n q hgood hinj
  linarith

end OMA.R_erdos_879_R1
