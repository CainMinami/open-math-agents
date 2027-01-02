import OMAReductions.R_oeis_a295196_R1

-- Reduction oeis-a295196.R1.H2.R1 of step oeis-a295196.R1.H2.

/-!
Membership asks for a Fermat base-2 pseudoprime condition together with a second congruence for
at least one of the distances `m = 3, 7, 15`. For odd `n` the three distances give three separate
primality criteria; each hypothesis below is the criterion for one distance.
-/

namespace OMA.R_oeis_a295196_R1_H2_R1

open OMA.S_oeis_a295196

/-- Odd `n` passing the Fermat test and the distance-3 congruence are prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 < n → 2 ^ (n - 1) ≡ 1 [MOD n] → cond 3 n → n.Prime

/-- Odd `n` passing the Fermat test and the distance-7 congruence are prime. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 < n → 2 ^ (n - 1) ≡ 1 [MOD n] → cond 7 n → n.Prime

/-- Odd `n` passing the Fermat test and the distance-15 congruence are prime. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 < n → 2 ^ (n - 1) ≡ 1 [MOD n] → cond 15 n → n.Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a295196_R1.H2 := by
  rintro h1 h2 h3 n hodd ⟨hn, hf, h | h | h⟩
  · exact h1 n hodd hn hf h
  · exact h2 n hodd hn hf h
  · exact h3 n hodd hn hf h

end OMA.R_oeis_a295196_R1_H2_R1
