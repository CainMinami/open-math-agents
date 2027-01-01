import OMAReductions.R_oeis_a282906_R1

namespace OMA.R_oeis_a282906_R1_H2_R1

open OMA.S_oeis_a282906

/-- Parity-padding bridge: since `5 = 2 + 3` is a prime partial sum, if every even integer
`m > 9994` is a sum of at most `4` prime partial sums, then every integer `n > 10000` is a sum
of at most `5` prime partial sums. -/
def H1 : Prop :=
  (∀ m : ℕ, 9994 < m → Even m → ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 4 ∧
    (∀ i, IsPrimePartialSum (b i)) ∧ ∑ i, b i = m) →
  ∀ n : ℕ, 10000 < n → ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 5 ∧
    (∀ i, IsPrimePartialSum (b i)) ∧ ∑ i, b i = n

/-- Even four-summand core: every even `m > 9994` is a sum of at most `4` prime partial sums. -/
def H2 : Prop :=
  ∀ m : ℕ, 9994 < m → Even m → ∃ (r : ℕ) (b : Fin r → ℕ), r ≤ 4 ∧
    (∀ i, IsPrimePartialSum (b i)) ∧ ∑ i, b i = m

theorem main : H1 → H2 → OMA.R_oeis_a282906_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a282906_R1_H2_R1
