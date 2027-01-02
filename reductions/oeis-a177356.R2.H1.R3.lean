import OMAReductions.R_oeis_a177356_R2

/-!
Split H1 of oeis-a177356.R2 by the residue of n modulo 4.

For the hypotheses, `n` is even and `n % 8 ≠ 2`, so `n % 4` is either `0`
(`n % 8 = 0` or `4`) or `2` (`n % 8 = 6`). The two cases are disjoint and
cover every instance the step asks about.
-/

namespace OMA.R_oeis_a177356_R2_H1_R3

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n z : ℕ, n % 4 = 0 → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

def H2 : Prop :=
  ∀ n z : ℕ, n % 4 = 2 → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H1 := by
  intro h1 h2 n z hn0 heven hclass hz hodd hno
  have h4 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases h4 with h | h
  · exact h1 n z h hn0 heven hclass hz hodd hno
  · exact h2 n z h hn0 heven hclass hz hodd hno

end OMA.R_oeis_a177356_R2_H1_R3
