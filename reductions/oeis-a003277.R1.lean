import OMAStatements.S_oeis_a003277
import Mathlib

/-!
# Reduction oeis-a003277.R1

Split at `k = 248`. `H1` is Michon's conjecture for odd cyclic `k ≤ 248`; it is proved in the leaf
`oeis-a003277.R1.H1` from an explicit Carmichael multiple of each such `k` (Korselt's criterion,
checked by the kernel). `H2` is the open tail `248 < k`.
-/

namespace OMA.R_oeis_a003277_R1

open OMA.S_oeis_a003277

/-- Michon's conjecture for `k ≤ 248`. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 248 → Odd k → IsCyclicNumber k → ∃ m : ℕ, k ∣ m ∧ IsCarmichael m

/-- Michon's conjecture for `k > 248`. -/
def H2 : Prop := ∀ k : ℕ, 248 < k → Odd k → IsCyclicNumber k → ∃ m : ℕ, k ∣ m ∧ IsCarmichael m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003277.main := by
  intro h1 h2 k hk hc
  by_cases h : k ≤ 248
  · exact h1 k h hk hc
  · exact h2 k (by omega) hk hc

end OMA.R_oeis_a003277_R1
