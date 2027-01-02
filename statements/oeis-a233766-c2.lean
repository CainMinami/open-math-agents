-- corrects: oeis-a233766
import Mathlib

/-!
OEIS A233766 (https://oeis.org/A233766). We use one-based positions in
A030133 starting with Lucas L₀ = 2, as in the initial 24 published terms.
The entry's 32-beat comment gives the correct period. We correct both
Barker's period and generating function, and assert minimality.
-/
namespace OMA.S_oeis_a233766_c2

/-- Consecutive Lucas digital roots, using the positive representative modulo 9. -/
def roots : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => let p := roots n; (p.2, (p.1 + p.2 - 1) % 9 + 1)

def eligible (m : ℕ) : Prop := ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (roots (Nat.nth eligible (n - 1) - 1)).1

/-- Coefficients in ascending order, including the zero constant term. -/
def numerator : List ℕ :=
  [0, 2, 9, 6, 7, 2, 9, 3, 7, 9, 7, 2, 9, 3, 2, 7, 6,
   7, 9, 3, 2, 7, 9, 6, 2, 9, 2, 7, 9, 6, 7, 2, 3]

open PowerSeries

theorem main :
    IsLeast {p : ℕ | 0 < p ∧ ∀ n : ℕ, 0 < n → a (n + p) = a n} 32 ∧
    PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X ^ 32) =
      PowerSeries.mk (fun n => ((numerator[n]?.getD 0 : ℕ) : ℚ)) := by sorry

end OMA.S_oeis_a233766_c2
