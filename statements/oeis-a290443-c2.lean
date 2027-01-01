-- corrects: oeis-a290443
import Mathlib

/-!
# OEIS A290443: Mathar's recurrence for Catalan(n)*Motzkin(n-1), middle term -2*n*(2n-1)^2

Source: https://oeis.org/A290443 and https://oeis.org/A001006 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @anmolspace).

A290443 (offset 1): "a(n) = Catalan(n)*Motzkin(n-1)." Data: 1, 2, 10, 56, 378, 2772, ...
Formula section: "Conjecture: n*(n+1)^2*a(n) -2*-n*(2*n-1)^2*a(n-1)
-12*(n-2)*(2*n-1)*(2*n-3)*a(n-2)=0. - R. J. Mathar, Aug 05 2017"

Formalization notes (as in the former edition). The term is C(n) * M(n-1). The Motzkin
numbers are specified over the rationals by their standard recurrence and initial values, as
in OEIS A001006. The recurrence involves a(n-2) and the offset is 1, so it is stated for
n >= 3.

What changed. The middle term is printed with the factor "-2*-n", and the former edition kept
the double sign (so +2*n*(2n-1)^2*a(n-1)); in that reading the claim fails on the first data
terms: at n = 3 it gives 3*16*10 + 2*3*25*2 - 12*1*5*3*1 = 600, not 0. This edition takes the
middle term as -2*n*(2n-1)^2*a(n-1), the reading named by the project's review of the former
edition. Check: n = 3 gives 480 - 300 - 180 = 0, and n = 4 gives
4*25*56 - 2*4*49*10 - 12*2*7*5*2 = 5600 - 3920 - 1680 = 0.
-/

namespace OMA.S_oeis_a290443_c2

/-- The Motzkin numbers, with the offset and recurrence of A001006. -/
def motzkin : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | k+2 => ((2*(k : ℚ)+5) * motzkin (k+1) + 3*((k : ℚ)+1) * motzkin k) / (k+4 : ℚ)

/-- Sequence A290443, used at indices `n ≥ 1`. -/
def a (n : ℕ) : ℚ := (catalan n : ℚ) * motzkin (n-1)

theorem main : ∀ n : ℕ, 3 ≤ n →
    (n : ℚ)*((n : ℚ)+1)^2*a n - 2*(n : ℚ)*(2*(n : ℚ)-1)^2*a (n-1)
      - 12*((n : ℚ)-2)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0 := by
  sorry

end OMA.S_oeis_a290443_c2
