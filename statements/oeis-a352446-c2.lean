-- corrects: oeis-a352446
import Mathlib

/-!
# Both formulas for https://oeis.org/A352446

A length d determines at most one consecutive partition of n, since increasing
the first part by one increases the sum by d. Count that length once if realized.
For A204217 the coefficient of x^n in ∑ d x^(d(d+1)/2)/(1-x^d)
receives d exactly when the exponent occurs for some geometric index j.
A003056(n) is the greatest d with d(d+1)/2 ≤ n, so this inequality
implements the cutoff in the odd divisor sum A341309.
The second identity is the coefficient formula for Kotesovec's generating
function ∑ 2k x^(k(2k+1))/(1-x^(2k)). All indices d and k start at one
and cannot exceed n for a contributing term.
-/

namespace OMA.S_oeis_a352446_c2
open Finset
open scoped Classical
noncomputable section

def realizes (n d : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∑ i ∈ range d, (m + i) = n

def a352446 (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 n, if Even d ∧ realizes n d then d else 0

def a204217 (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 n, if ∃ j : ℕ, d * (d + 1) / 2 + d * j = n then d else 0

def a341309 (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 n, if Odd d ∧ d ∣ n ∧ d * (d + 1) / 2 ≤ n then d else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    a352446 n + a341309 n = a204217 n ∧
    a352446 n = ∑ k ∈ Icc 1 n,
      if ∃ j : ℕ, k * (2 * k + 1) + 2 * k * j = n then 2 * k else 0 := by
  sorry

end
end OMA.S_oeis_a352446_c2
