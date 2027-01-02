-- corrects: oeis-a266839
import Mathlib

/-!
# Rule 67: the binary value of the expanding central window

Source: https://oeis.org/A266839, formulas of Barker and Keller.
See review #160001. At n = 3 the row has value 97 while the odd
formula gives 193/2. Start that formula at the next odd index, 5.
The recurrence, generating function and even range are unchanged.
Natural division implements the floor in the odd formula. Row 0 has a
single black site, and row n lists sites -n to n, most significant first.
The exterior is uniform and evolves according to the same rule.
-/

namespace OMA.S_oeis_a266839_c2

def update (l c r : Bool) : Bool :=
  (67 : ℕ).testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Each step also updates the common value on both infinite tails. -/
def background : ℕ → Bool
  | 0 => false
  | n + 1 => let b := background n; update b b b

/-- Slide a three-cell window from left to right. -/
def scan (l c : Bool) : List Bool → List Bool
  | [] => []
  | r :: rs => update l c r :: scan c r rs

/-- Sites -n through n, represented in increasing order. -/
def row : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
    let b := background n
    scan b b (row n ++ [b, b])

def a (n : ℕ) : ℕ := Nat.ofDigits 2 ((row n).map Bool.toNat).reverse

open PowerSeries in
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℚ) = 25 * a (n - 2) - 152 * a (n - 4) + 128 * a (n - 6)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 8 * X ^ 2) : PowerSeries ℚ) = 1 + 4 * X - 15 * X ^ 2 - 3 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 - 172 * X ^ 6 - 28 * X ^ 7 + 192 * X ^ 8 - 64 * X ^ 9) ∧
    (∀ n : ℕ, 4 < n → Odd n → (a n : ℚ) = 2 * 4 ^ n - 61 * 8 ^ (n / 2) / 16 - 1) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = 23 * 8 ^ (n / 2) / 16) := by
  sorry

end OMA.S_oeis_a266839_c2
