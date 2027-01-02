import OMAReductions.R_oeis_a179792_R1
import Mathlib

/-!
# Splitting the small common factor case at `x = 15000`

Source: https://oeis.org/A179792

Step `oeis-a179792.R1.H2` asks that `x^9` lies at least `114852386371373` above the largest square below it, for
non-square `x > 10637` in the small common factor case. For `10637 < x < 15000` this is a finite kernel computation
over all non-square `x` (the gcd condition is not needed there). It is proved in this file as
`H1_holds`. The tail `x ≥ 15000` is the open part `H2`.
-/

namespace OMA.R_oeis_a179792_R1_H2_R1

open OMA.S_oeis_a179792

set_option maxHeartbeats 1000000 in
/-- The kernel table over all non-square `x` in range. -/
lemma table : ∀ k < 4362,
    ¬ IsSquare (k + 10638) → ((k + 10638) ^ 9).sqrt ^ 2 < (k + 10638) ^ 9 →
      114852386371373 ≤ (k + 10638) ^ 9 - ((k + 10638) ^ 9).sqrt ^ 2 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The finite range `10637 < x < 15000`. -/
def H1 : Prop :=
  ∀ x : ℕ, 10637 < x → x < 15000 → ¬ IsSquare x → (x ^ 9).sqrt ^ 2 < x ^ 9 →
    1 < Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) →
    Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) < 114852386371373 →
      114852386371373 ≤ x ^ 9 - (x ^ 9).sqrt ^ 2

/-- The tail `x ≥ 15000`. -/
def H2 : Prop :=
  ∀ x : ℕ, 15000 ≤ x → ¬ IsSquare x → (x ^ 9).sqrt ^ 2 < x ^ 9 →
    1 < Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) →
    Nat.gcd (x ^ 9) ((x ^ 9).sqrt ^ 2) < 114852386371373 →
      114852386371373 ≤ x ^ 9 - (x ^ 9).sqrt ^ 2

theorem H1_holds : H1 := by
  intro x h1 h2 hs hlt _ _
  have t := table (x - 10638) (by omega)
  rw [show x - 10638 + 10638 = x by omega] at t
  exact t hs hlt

theorem main : H1 → H2 → OMA.R_oeis_a179792_R1.H2 := by
  intro h1 h2 x hx
  by_cases hb : x < 15000
  · exact h1 x hx hb
  · exact h2 x (by omega)

end OMA.R_oeis_a179792_R1_H2_R1
