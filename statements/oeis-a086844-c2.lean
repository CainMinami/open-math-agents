-- corrects: oeis-a086844
import Mathlib

/-!
Benoit Cloitre's conjecture of August 10, 2003, https://oeis.org/A086844.
The displayed sequence has z = 2. We store the term of rank n+1 at index n.
Strict increase and exact range require an infinite enumeration of all
positive seeds with entirely odd orbits, with no default values.
-/
namespace OMA.S_oeis_a086844_c2

noncomputable def r (z : ℕ) : ℝ :=
  ((z : ℝ) + Real.sqrt ((z : ℝ)^2 + 4 * z)) / 2

noncomputable def step (z : ℕ) (m : ℤ) : ℤ := ⌊r z * m⌋

def good (z m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, Odd ((step z)^[k] (m : ℤ))

theorem main : ∀ z : ℕ, 1 ≤ z → ∃ a : ℕ → ℕ,
    StrictMono a ∧ Set.range a = {m | good z m} ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
      (a (n + p) : ℤ) - 4 * ((n : ℤ) + p + 1) =
      (a n : ℤ) - 4 * ((n : ℤ) + 1) := by sorry

end OMA.S_oeis_a086844_c2
