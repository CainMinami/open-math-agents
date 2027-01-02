-- corrects: oeis-a048896
import Mathlib

/-!
Daniel Forgues's Maclaurin comment at https://oeis.org/A048896.
The term indexed by n ≥ 1 has degree 2n. Its sign is carried by
A117972(n+1), using the factorial formula at https://oeis.org/A117972.
Real.sinc gives the removable extension at zero.
-/
namespace OMA.S_oeis_a048896_c2

def a (n : ℕ) : ℕ := 2 ^ ((Nat.digits 2 (n + 1)).sum - 1)

def signedDen (m : ℕ) : ℤ :=
  (-1) ^ m * ((Nat.factorial (2 * m) : ℚ) / 2 ^ (2 * m + 1)).num

theorem main :
    ∃ c : ℕ → ℚ,
      (∀ x : ℝ, HasSum (fun k : ℕ => (c k : ℝ) * x ^ (2 * (k + 1)))
        (1 - Real.sinc x ^ 2)) ∧
      ∀ k : ℕ, (c k).num = (-1 : ℤ) ^ (k + 2) * a (k + 1) ∧
        (c k).den = (signedDen (k + 2)).natAbs := by sorry

end OMA.S_oeis_a048896_c2
