import OMAStatements.S_oeis_a243890
import Mathlib

/-!
# Reduction oeis-a243890.R1

Split at `n = 22`. `H1` is the finite range `1 ≤ n ≤ 22`; it is proved below as `H1_holds` from a
table of rows `(n, e, d)`: either `e` is a proper divisor of `f n` (so `f n` is not prime), or
`f n = 521`, or `d` is a proper divisor of `2 ^ f n - 1` (known Mersenne factors, e.g.
`7432339208719 ∣ 2 ^ 101 - 1`). The kernel checks each divisibility. `H2` is the open tail.
-/

namespace OMA.R_oeis_a243890_R1

open OMA.S_oeis_a243890

/-- The finite range `1 ≤ n ≤ 22`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 22 → (f n).Prime → f n ≠ 521 → ¬ (2 ^ f n - 1).Prime

/-- The open tail `22 < n`. -/
def H2 : Prop := ∀ n : ℕ, 22 < n → (f n).Prime → f n ≠ 521 → ¬ (2 ^ f n - 1).Prime

theorem rows_ok : ∀ x ∈ ([(1, 3, 0), (2, 0, 7432339208719), (3, 0, 86656268566282183151), (4, 3, 0), (5, 0, 535006138814359), (6, 0, 9511), (7, 3, 0), (8, 0, 1256303), (9, 0, 0), (10, 3, 0), (11, 0, 1943118631), (12, 0, 4567), (13, 3, 0), (14, 0, 7529), (15, 17, 0), (16, 3, 0), (17, 17, 0), (18, 19, 0), (19, 3, 0), (20, 19, 0), (21, 0, 1235417), (22, 3, 0)] : List (ℕ × ℕ × ℕ)),
    (2 ≤ x.2.1 ∧ x.2.1 < f x.1 ∧ f x.1 % x.2.1 = 0) ∨ f x.1 = 521 ∨
      (2 ≤ x.2.2 ∧ x.2.2 < 2 ^ f x.1 - 1 ∧ (2 ^ f x.1 - 1) % x.2.2 = 0) := by
  decide +kernel

theorem cover : ∀ n < 23, n = 0 ∨ ∃ x ∈ ([(1, 3, 0), (2, 0, 7432339208719), (3, 0, 86656268566282183151), (4, 3, 0), (5, 0, 535006138814359), (6, 0, 9511), (7, 3, 0), (8, 0, 1256303), (9, 0, 0), (10, 3, 0), (11, 0, 1943118631), (12, 0, 4567), (13, 3, 0), (14, 0, 7529), (15, 17, 0), (16, 3, 0), (17, 17, 0), (18, 19, 0), (19, 3, 0), (20, 19, 0), (21, 0, 1235417), (22, 3, 0)] : List (ℕ × ℕ × ℕ)), x.1 = n := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n h1 hN hp h521
  rcases cover n (by omega) with h | ⟨x, hx, rfl⟩
  · omega
  rcases rows_ok x hx with ⟨he2, helt, hdvd⟩ | h | ⟨hd2, hdlt, hdvd⟩
  · exact absurd hp (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd) he2 helt)
  · exact absurd h h521
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd) hd2 hdlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243890.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 22
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a243890_R1
