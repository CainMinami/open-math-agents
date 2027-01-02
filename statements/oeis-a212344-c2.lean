-- corrects: oeis-a212344
import Mathlib

namespace OMA.S_oeis_a212344_c2

/-- Writing the permutation in one-line notation, split at the middle
entry of a potential 132 occurrence. -/
def Avoids132 (w : List ℕ) : Prop :=
  ∀ (l : List ℕ) (y : ℕ) (r : List ℕ), w = l ++ y :: r →
    ∀ x ∈ l, ∀ z ∈ r, x < z → z < y → False

/-- Count matches of MMP(0,3,0,0), scanning the word with prefix p.
The northwest quadrant contains earlier entries strictly above y. -/
def matchesNW (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: r =>
    (if 3 ≤ (p.filter (fun x => y < x)).length then 1 else 0) +
      matchesNW (p ++ [y]) r

open Classical in
/-- Coefficient of x^(n-3) in Q for n ≥ 3. Each permutation of
0,...,n-1 contributes one monomial of degree its match count. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((List.range n).permutations.toFinset.filter fun w =>
    Avoids132 w ∧ matchesNW [] w = n - 3).card

/-- A212344, with offset 3. The second identity is Mathar's recurrence
at index n+4. -/
theorem main :
    ∀ n : ℕ, a (n + 3) = 5 * catalan n ∧
      (n + 2) * a (n + 4) = 2 * (2 * n + 1) * a (n + 3) := by sorry

end OMA.S_oeis_a212344_c2
