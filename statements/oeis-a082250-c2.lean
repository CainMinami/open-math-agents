-- corrects: oeis-a082250
import Mathlib

/-!
# A082250 — Divisibility of successive decimal blocks

We interpret the conjecture at https://oeis.org/A082250 with block length
equal to the divisor, as in https://oeis.org/A082249 where both are seven.
The bounds keep all 2n entries at decimal width r. Reversal changes the
order of the entries while preserving the digits within each entry.
-/

namespace OMA.S_oeis_a082250_c2

def concat (r : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * 10^r + x) 0

theorem main : ∀ n r s : ℕ, 0 < n → 0 < r →
    10^(r-1) ≤ s → s + 2*n ≤ 10^r →
    let first := List.range' s n
    let next := List.range' (s+n) n
    (n ∣ concat r first → n ∣ concat r next) ∧
      (n ∣ concat r first.reverse → n ∣ concat r next.reverse) := by sorry

end OMA.S_oeis_a082250_c2
