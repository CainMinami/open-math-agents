-- corrects: mo-378279
import Mathlib

/-!
For real x tending to infinity, minimize over the nonempty sums (3 ≤ q ≤ √x).
The bounds give the order up to a factor of four. By Mertens' product theorem
the displayed scale is of order x / log log x.
Source https://mathoverflow.net/questions/378279/euler-function-summation
-/
namespace OMA.S_mo_378279_c2

open Finset Filter

def unitsBelow (n : ℕ) := (Ico 1 n).filter fun a => Nat.Coprime a n

noncomputable def E (x : ℝ) (q : ℕ) : ℝ := x / q *
  ∑ a ∈ (unitsBelow q).erase 1, ∑ b ∈ unitsBelow a,
    (Nat.totient (a + b*q) : ℝ) / ((a : ℝ) * (a + b*q : ℕ))

noncomputable def scale (x : ℝ) : ℝ :=
  x * ∏ p ∈ Nat.primesLE (Nat.log 16 ⌊x⌋₊), (1 - (p : ℝ)⁻¹)

theorem main : ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, 3 ≤ q ∧ (q : ℝ)^2 ≤ x ∧
    (∀ r : ℕ, 3 ≤ r → (r : ℝ)^2 ≤ x → E x q ≤ E x r) ∧
    0 < scale x ∧ scale x / 4 ≤ E x q ∧ E x q ≤ scale x := by sorry

end OMA.S_mo_378279_c2
