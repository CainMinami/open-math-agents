import OMAReductions.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Separate the band (400, 500] by the size of the least witness `k`.
`H1` holds the 92 values of `n` whose least witness gives a prime small enough for an elliptic curve
certificate in the kernel. `H2` holds six values for which a probable prime is known but larger:
`(n, k)` = (412, 1633), (419, 713), (452, 702), (479, 546), (485, 667), (500, 1100).
`H3` holds the two values for which no `k` below about 2170 gives a probable prime.
-/

namespace OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a247342

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 500 → n ∉ ([412, 419, 443, 452, 479, 485, 497, 500] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

def H2 : Prop :=
  ∀ n : ℕ, n ∈ ([412, 419, 452, 479, 485, 500] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

def H3 : Prop :=
  ∀ n : ℕ, n = 443 ∨ n = 497 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hlo hhi
  by_cases h : n = 443 ∨ n = 497
  · exact h3 n h
  by_cases h' : n ∈ ([412, 419, 452, 479, 485, 500] : List ℕ)
  · exact h2 n h'
  · refine h1 n hlo hhi fun hn => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn h'
    omega

end OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
