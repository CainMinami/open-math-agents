-- corrects: mo-402958
import Mathlib.Init

/-!
Trace of the regularized Gram inverse, https://mathoverflow.net/questions/402958
Credit: @pankajarm
Background on the proposed scalar approximation. For a finite list of rational
eigenvalues summing to the list length and with positive shifts, the inverse
trace (sum of shifted reciprocals) times (a+1)² exceeds or equals the dimension
times a+1. Its exact excess is a weighted sum of squared deviations from one.
This addresses the finite spectral calculation only. It does not establish a
Gaussian limit or replace a random matrix by its expectation.
-/

namespace OMA.S_mo_402958_c2

def total (f : Rat → Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => f x + total f xs

def inverseTrace (a : Rat) := total (fun x => 1 / (a + x))

def excess (a : Rat) := total (fun x => (1 - x) * (1 - x) * (1 / (a + x)))

def size := total (fun _ => 1)

theorem main : ∀ (xs : List Rat) (a : Rat), 0 < a →
    (∀ x ∈ xs, 0 < a + x) → total (fun x => x) xs = size xs →
    inverseTrace a xs * ((a + 1) * (a + 1)) = size xs * (a + 1) + excess a xs ∧
    size xs * (a + 1) ≤ inverseTrace a xs * ((a + 1) * (a + 1)) := by sorry

end OMA.S_mo_402958_c2
