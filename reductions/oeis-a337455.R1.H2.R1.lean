import OMAReductions.R_oeis_a337455_R1

namespace OMA.R_oeis_a337455_R1_H2_R1

open OMA.S_oeis_a337455

/-- `Nat.nth`–`Nat.count` duality bridge: positive lower counting density `x ≤ D * Nat.count InSeq x`
of `{m + Ω(m)}` implies the `n`-th term linear growth bound `a n ≤ C * n`. -/
def H1 : Prop :=
  (by
    classical
    exact ∃ D M : ℕ, 1 ≤ D ∧ ∀ x : ℕ, M ≤ x → x ≤ D * Nat.count InSeq x) →
  ∃ C N : ℕ, ∀ n ≥ N, a n ≤ C * n

/-- Positive lower counting density core for `InSeq` (`v = m + Ω(m)`). -/
def H2 : Prop := by
  classical
  exact ∃ D M : ℕ, 1 ≤ D ∧ ∀ x : ℕ, M ≤ x → x ≤ D * Nat.count InSeq x

theorem main : H1 → H2 → OMA.R_oeis_a337455_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a337455_R1_H2_R1
