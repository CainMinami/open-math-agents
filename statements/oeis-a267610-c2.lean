-- corrects: oeis-a267610
import Mathlib

/-!
https://oeis.org/A267610 and https://oeis.org/A267700

We use Wiseman's nondecreasing positive binary-containment pairs for A267700.
The printed formula fails at 2. The shift agrees with the strict pairs up to n+1
in the examples. The first equality states Rascoe's generating function coefficient
by coefficient: [x^n] (A(x)/x - (1+x)/(1-x)^2)/x = A006046(n+2) - (2*n+3).
Both divisions remove zero constant terms.
-/
namespace OMA.S_oeis_a267610_c2

def cell : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | t + 1 => fun i => (182 : ℕ).testBit
      (4 * (cell t (i-1)).toNat + 2 * (cell t i).toNat + (cell t (i+1)).toNat)

def off (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2*t+1), if cell t ((j : ℤ) - t) then 0 else 1

def a (n : ℕ) : ℕ := ∑ t ∈ Finset.range (n+1), off t

def A006046 (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m+1), m.choose k % 2

/-- Compare the low bits and recurse on the remaining digits. -/
def contained (k m : ℕ) : Bool :=
  if m = 0 then decide (k = 0)
  else decide (k % 2 ≤ m % 2) && contained (k/2) (m/2)
termination_by m
decreasing_by omega

def A267700 (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range (t+1),
    (contained (j+1) (t+1)).toNat

theorem main :
    (∀ n, a n + (2*n+3) = A006046 (n+2)) ∧
    (¬ ∀ n, (a n : ℤ) = (A267700 n : ℤ) - n) ∧
    (∀ n, (a n : ℤ) = (A267700 (n+1) : ℤ) - (n+1 : ℕ)) := by
  sorry

end OMA.S_oeis_a267610_c2
