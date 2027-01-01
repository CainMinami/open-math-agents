-- corrects: oeis-a253778
import Mathlib

/-!
A253778, https://oeis.org/A253778
We characterize the integer starts by the sum of cubes for the companion
root A253779 specified in the entry (including the initial zero).
Uniqueness concerns this root only. Index zero pads the ordinary series.
-/
namespace OMA.S_oeis_a253778_c2

def m (n : ℕ) : ℕ := (3*n-1)/2

def start (n : ℕ) (b : ℤ) : Prop :=
  ∃ c : ℤ, 6*c = (m n : ℤ) * ((m n : ℤ)^2-1) * ((m n : ℤ)^2+2) ∧
    ∑ i ∈ Finset.range (m n ^ 3), (b + (i : ℤ))^3 = c^3

theorem main :
    ∃ a : ℕ → ℤ, a 0 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → ∀ b : ℤ, start n b ↔ b = a n) ∧
    (∀ n : ℕ, 1 ≤ n → Even n →
      64*a n = 54*(n : ℤ)^4 - 252*(n : ℤ)^3 + 312*(n : ℤ)^2 - 144*n + 64) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n →
      64*a n = 54*(n : ℤ)^4 - 180*(n : ℤ)^3 + 96*(n : ℤ)^2 - 12*n + 42) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((PowerSeries.X - 1)^5 * (PowerSeries.X + 1)^4) =
      -PowerSeries.X^2 * (PowerSeries.X^7 + 5*PowerSeries.X^6 + 60*PowerSeries.X^5 +
        69*PowerSeries.X^4 + 147*PowerSeries.X^3 + 36*PowerSeries.X^2 +
        8*PowerSeries.X - 2) := by sorry

end OMA.S_oeis_a253778_c2
