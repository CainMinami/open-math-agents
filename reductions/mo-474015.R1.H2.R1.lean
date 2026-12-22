import OMAReductions.R_mo_474015_R1

namespace OMA.R_mo_474015_R1_H2_R1

/-- Bridge from the pure `ℕ` small-root non-concentration core (incorporating the unconditional
cubic root floor `7 < p` and `p + 2 ≤ a.val ^ 3`) to the real-`ε` formulation. -/
def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    13 * {p : ℕ | 7 < p ∧ p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ p + 2 ≤ a.val ^ 3 ∧ K * a.val ≤ p}.ncard ≤
      Nat.primeCounting x) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    13 * {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}.ncard ≤
      Nat.primeCounting x

/-- Pure `ℕ` non-concentration core for small cube roots of `2` modulo splitting primes. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    13 * {p : ℕ | 7 < p ∧ p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ p + 2 ≤ a.val ^ 3 ∧ K * a.val ≤ p}.ncard ≤
      Nat.primeCounting x

theorem main : H1 → H2 → OMA.R_mo_474015_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_474015_R1_H2_R1
