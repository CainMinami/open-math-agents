-- corrects: oeis-a269845
import Mathlib

/-!
OEIS A269845, https://oeis.org/A269845/a269845_1.pdf.
In unit grid coordinates measured right and down, the diagonal is
(t*n,t*(n+1)). V i and H i are the times at vertical line i and
horizontal line i+1. Each segment between consecutive crossings is
the hypotenuse of a shaded triangle with axis-parallel legs.
The last column's first triangle supplies the candidate unit.
-/
namespace OMA.S_oeis_a269845_c2

def V (n i : ℕ) : ℚ := (i : ℚ) / n
def H (n i : ℕ) : ℚ := ((i : ℚ) + 1) / (n + 1 : ℚ)

def area (n : ℕ) (s t : ℚ) : ℚ :=
  (t * n - s * n) * (t * (n + 1) - s * (n + 1)) / 2

def first (n i : ℕ) := area n (V n i) (H n i)
def second (n i : ℕ) := area n (H n i) (V n (i + 1))
def unitArea (n : ℕ) := first n (n - 1)

def rowSum (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.range n, (first n i + second n i)) / unitArea n

def A100157 (m : ℕ) : ℚ := (16 * (m : ℚ)^3 - 12 * (m : ℚ)^2 + 2 * m) / 6
def A258582 (m : ℕ) : ℚ := (m : ℚ) * (2*m + 1) * (4*m + 1) / 3

theorem main :
    (∀ n : ℕ, 1 ≤ n → 0 < unitArea n ∧
      ∀ i : ℕ, i < n →
        V n i < H n i ∧ H n i < V n (i+1) ∧
        unitArea n ≤ first n i ∧ unitArea n ≤ second n i ∧
        first n i / unitArea n = ((n - i : ℕ) : ℚ)^2 ∧
        second n i / unitArea n = ((i+1 : ℕ) : ℚ)^2) ∧
    (∀ m : ℕ, 1 ≤ m → rowSum (2*m-1) / 2 = A100157 m) ∧
    (∀ m : ℕ, 1 ≤ m → rowSum (2*m) / 2 = A258582 m) := by
  sorry

end OMA.S_oeis_a269845_c2
