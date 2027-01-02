import OMAReductions.R_oeis_a087669_R3

-- Reduction oeis-a087669.R3.H1.R1 of step oeis-a087669.R3.H1
-- Splits the even-n case of A087669 (x |-> x * floor x reaches an integer from (2n+1)/n)
-- into H1 (all powers of two n = 2^a, a >= 1, which reach an integer in ceil(log2(a+1)) steps)
-- and H2 (even n >= 1 that are not powers of two).

namespace OMA.R_oeis_a087669_R3_H1_R1

open OMA.S_oeis_a087669

/-- Even powers of two n = 2^a (a >= 1) always reach an integer under x |-> x * floor x. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 1 ≤ n → (∃ a : ℕ, n = 2 ^ a) →
    ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

/-- Remaining even n >= 1 that are not powers of two. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 1 ≤ n → (¬ ∃ a : ℕ, n = 2 ^ a) →
    ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

theorem main : H1 → H2 → OMA.R_oeis_a087669_R3.H1 := by
  intro h1 h2 n heven hpos
  by_cases hpow : ∃ a : ℕ, n = 2 ^ a
  · exact h1 n heven hpos hpow
  · exact h2 n heven hpos hpow

end OMA.R_oeis_a087669_R3_H1_R1
