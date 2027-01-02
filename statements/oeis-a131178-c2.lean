-- corrects: oeis-a131178
import Mathlib

/-!
OEIS A131178 (https://oeis.org/A131178), offset 1.
The tree recurrence counts a singleton, two unary colors, and unordered
pairs of nonempty subtrees with the remaining labels distributed between them.
We read Q in the November 19 conjecture as the October 2 continued fraction
in the same entry. The infinite fraction is interpreted coefficientwise,
cutting Q off at 1 after d levels. All denominators have nonzero constant term.
-/
namespace OMA.S_oeis_a131178_c2

open PowerSeries

def terms : ℕ → List ℕ
  | 0 => [0, 1]
  | k + 1 =>
    let L := terms k
    L ++ [2 * L.getD (k + 1) 0 +
      (((List.range k).map fun j =>
        Nat.choose (k + 1) (j + 1) * L.getD (j + 1) 0 * L.getD (k - j) 0).sum) / 2]

def a (n : ℕ) : ℕ := (terms n).getD n 0

noncomputable def D (k : ℕ) : PowerSeries ℚ := 1 - 2 * X * (k + 1 : PowerSeries ℚ)

noncomputable def B (k : ℕ) : PowerSeries ℚ := X^2 * (k + 1 : PowerSeries ℚ) * ((k : PowerSeries ℚ) + 2)

noncomputable def Q : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, k => D k - B k * (2 * Q d (k + 1))⁻¹

noncomputable def T (d k : ℕ) : PowerSeries ℚ :=
  1 - B k * (B k - 2 * D k * D (k + 1) * (Q d (k + 1))⁻¹)⁻¹

theorem main : ∀ n : ℕ, ∃ N : ℕ, ∀ d ≥ N,
    coeff n (T d 0 * (D 0)⁻¹ - 1) = (a n : ℚ) := by sorry

end OMA.S_oeis_a131178_c2
