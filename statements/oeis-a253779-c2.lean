-- corrects: oeis-a253779
import Mathlib

/-!
OEIS A253779, https://oeis.org/A253779, Colin Barker's conjectures.
Use the entry's specified starting integer for each block, including the
one-term block at zero. The sequence is characterized by the sums themselves.
Index zero is padding for the ordinary generating function.
-/

namespace OMA.S_oeis_a253779_c2

def m (n : ℕ) : ℕ := (3 * n - 1) / 2

def block (n : ℕ) (c : ℤ) : Prop :=
  let t : ℤ := m n
  ∃ b : ℤ, 6 * b = (t - 1) * (t ^ 2 * (t - 2) - 4 * (t + 1)) ∧
    (∑ i ∈ Finset.range (m n ^ 3), (b + (i : ℤ)) ^ 3) = c ^ 3

open PowerSeries in
theorem main :
    ∃ a : ℕ → ℤ, a 0 = 0 ∧
      (∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ m n ^ 3 ∧ ∀ c : ℤ, block n c ↔ c = a n) ∧
      (∀ n : ℕ, 1 ≤ n → Even n →
        64 * a n = 81 * (n : ℤ)^5 - 270 * (n : ℤ)^4 + 396 * (n : ℤ)^3 -
          312 * (n : ℤ)^2 + 96 * (n : ℤ)) ∧
      (∀ n : ℕ, 1 ≤ n → Odd n →
        64 * a n = 81 * (n : ℤ)^5 - 135 * (n : ℤ)^4 + 126 * (n : ℤ)^3 -
          66 * (n : ℤ)^2 - 15 * (n : ℤ) + 9) ∧
      PowerSeries.mk a * ((X - 1)^6 * (X + 1)^5) =
        6 * X^2 * (X^8 + 29 * X^7 + 55 * X^6 + 241 * X^5 + 158 * X^4 +
          241 * X^3 + 55 * X^2 + 29 * X + 1) := by
  sorry

end OMA.S_oeis_a253779_c2
