-- corrects: oeis-a115047
import Mathlib

/-!
# Divisibility at prime recurrence indices of A115047

We take primes strictly above the initial index 3, since a(3) = 1. Below b(k)=a(k+3). In the recurrence for a(m+4), write the
source summation index as j+1 and put k=m-j.

Source: https://oeis.org/A115047 (OEIS Foundation, CC BY-SA 4.0).
Credit: @Solitude1312
-/

namespace OMA.S_oeis_a115047_c2

/-- The numerator of the original recurrence for a(m+4). -/
def numerator (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (m + 4).choose (j + 2) *
    f j * f (m - j) * (j + 1) * ((m - j) + 1)

/-- b(k) is the source term a(k+3). -/
def b (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    let m := n - 1
    numerator m (fun i => if _h : i < n then b i else 0) / (2 * (m + 3))
termination_by n

theorem main : ∀ p : ℕ, 3 < p → p.Prime → p ∣ b (p - 3) := by
  sorry

end OMA.S_oeis_a115047_c2
