-- corrects: oeis-a309037
import Mathlib

/-!
OEIS A309037 (Eliora Ben-Gurion), https://oeis.org/A309037.
Columns are written units first. Each new layer doubles the old
columns and puts a 2 at each end. A column may exceed nine, so
decimal carries must propagate before reading off the digits.
Index zero pads the ordinary generating function.
-/
namespace OMA.S_oeis_a309037_c2
open PowerSeries

def columns : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | n + 2 => 2 :: ((columns (n + 1)).map (2 * ·) ++ [2])

def carry : List ℕ → ℕ → ℕ
  | [], c => c
  | d :: ds, c => (d + c) % 10 + 10 * carry ds ((d + c) / 10)

def a (n : ℕ) : ℕ := carry (columns n) 0

/-- Colin Barker's three conjectures, July 2019. The denominator
has constant coefficient one, so clearing it is reversible. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - X) * (1 - 20 * X) * (1 - 100 * X)) = 2 * X * (1 - 10 * X) * (1 + 10 * X) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (-80 - 3 * 4 ^ n * 5 ^ (1 + n) + 19 * 100 ^ n) / 760) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 121 * a (n - 1) - 2120 * a (n - 2) + 2000 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a309037_c2
