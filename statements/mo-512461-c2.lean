-- corrects: mo-512461
import Mathlib

namespace OMA.S_mo_512461_c2

open Finset

/-! A subset S of {0,...,n} encodes exactly the exponents carrying a minus sign.
The polynomial has degree n even when n belongs to S. -/
def mass (S : Finset ℕ) (x : ℝ) : ℝ := ∑ i ∈ S, x ^ i

def value (n : ℕ) (S : Finset ℕ) (x : ℝ) : ℝ :=
  mass (range (n+1)) x - 2 * mass S x

noncomputable def f (n : ℕ) : ℕ := by
  classical
  exact (((range (n+1)).powerset).filter fun S => ∀ x : ℝ, 0 ≤ x → 0 ≤ value n S x).card

def shapes (n : ℕ) : Finset (Finset ℕ) :=
  (range (n+1)).powerset.filter fun S => 0 ∈ S ∧ 2 * S.card ≤ n+1

noncomputable def boundary (n : ℕ) (S : Finset ℕ) (x : ℝ) : ℝ :=
  (Real.log (mass (range (n+1)) x) - Real.log (2 * mass S x)) / Real.log x

noncomputable def lower (n : ℕ) (S : Finset ℕ) : ℝ :=
  sSup (insert 0 ((fun x => min ((n : ℝ)+1) (boundary n S x)) '' Set.Ioo 0 1))

noncomputable def upper (n : ℕ) (S : Finset ℕ) : ℝ :=
  sInf (insert ((n - S.sup id : ℕ) : ℝ)
    ((fun x => max (-1) (boundary n S x)) '' Set.Ioi 1))

/-! The all-positive word contributes one. Each remaining shape contributes
the number of integers in a single interval. Clipping outside [0,n] permits
unbounded logarithmic slopes at 1. -/
theorem main : ∀ n : ℕ, f n = 1 + ∑ S ∈ shapes n,
    (⌊upper n S + 1⌋₊ - ⌈lower n S⌉₊) := by sorry

end OMA.S_mo_512461_c2
