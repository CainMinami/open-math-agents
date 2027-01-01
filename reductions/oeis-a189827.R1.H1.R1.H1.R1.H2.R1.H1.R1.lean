import OMAReductions.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction oeis-a189827.R1.H1.R1.H1.R1.H2.R1.H1.R1

Write `p = s + 1`. Then `3 ^ e * p - 2 = 3 ^ e * s + (3 ^ e - 2)`, so the leaf asks for
arbitrarily large `s` with both linear forms `s + 1` and `3 ^ e * s + (3 ^ e - 2)` prime.
This pair has no fixed prime divisor: at `2` and `3` take `s = 0` (then `3 ^ e - 2` is odd
and `≡ 1 (mod 3)`), and at a prime `l ≥ 5` one of `s = 0, 1` avoids `l`, since
`l ∣ 3 ^ e - 2` and `l ∣ 2 * 3 ^ e - 2` would force `l ∣ 2`. So:

* `H1`: the two-form case of Dickson's conjecture (open; same statement as the two-form
  hypothesis used in `oeis-a248597-c2.R1` and `oeis-a248597.R1.H2.R1`);
* `H2`: the local admissibility of the pair `s + 1, 3 ^ e * s + (3 ^ e - 2)` for `e > 0`.
-/

namespace OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- Two positive slopes and no fixed prime divisor give simultaneous primes. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < c →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ (a*t + b)*(c*t + d)) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (a*t + b).Prime ∧ (c*t + d).Prime

/-- The pair `s + 1, 3 ^ e * s + (3 ^ e - 2)` has no fixed prime divisor. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e → ∀ l : ℕ, l.Prime → ∃ s : ℕ, ¬ l ∣ (1*s + 1)*(3^e*s + (3^e - 2))

theorem main : H1 → H2 → OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro dickson adm e B he _ _
  have e0 : 0 < e := by omega
  have hc : 0 < 3^e := by positivity
  have h2 : 2 ≤ 3^e := by
    have : 3^1 ≤ 3^e := Nat.pow_le_pow_right (by norm_num) e0
    simpa using this.trans' (by norm_num)
  obtain ⟨s, hs, hp, hq⟩ := dickson 1 1 (3^e) (3^e - 2) (by norm_num) hc (adm e e0) B
  refine ⟨s + 1, by omega, by simpa [add_comm] using hp, ?_⟩
  have key : 3^e*(s+1) - 2 = 3^e*s + (3^e - 2) := by
    rw [mul_add, mul_one]; omega
  rw [key]; exact hq

end OMA.R_oeis_a189827_R1_H1_R1_H1_R1_H2_R1_H1_R1
