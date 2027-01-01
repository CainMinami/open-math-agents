-- corrects: oeis-a242364
import Mathlib

/-!
Clark Kimberling's conjectures at https://oeis.org/A242364.
We follow the Mathematica program and the six printed rows. The union
in the prose gives candidates only, since 2 - 1 already repeats 1.
At index k the state stores the printed row k+1 and all earlier entries.
Sorting a row does not affect any of the four counts.
Both parity indices are nonnegative starting at printed row 3.
-/

namespace OMA.S_oeis_a242364_c2

def candidates (s : Finset ℤ) : Finset ℤ :=
  s.image (fun x => 2 * x) ∪ s.image (fun x => 1 - x) ∪ s.image (fun x => 2 - x)

def generation : ℕ → Finset ℤ × Finset ℤ
  | 0 => ({1}, ∅)
  | k + 1 =>
    let (current, earlier) := generation k
    let seen := earlier ∪ current
    (candidates current \ seen, seen)

/-- One-based row numbering, with an unused empty row zero. -/
def g : ℕ → Finset ℤ
  | 0 => ∅
  | k + 1 => (generation k).1

theorem main :
    (∀ n : ℕ, 2 ≤ n → (g n).card = 2 * Nat.fib (n - 1) ∧
      2 * ((g n).filter (0 < ·)).card = (g n).card) ∧
    (∀ n : ℕ, 3 ≤ n → ((g n).filter Even).card = 2 * Nat.fib (n - 2) ∧
      ((g n).filter Odd).card = 2 * Nat.fib (n - 3)) := by sorry

end OMA.S_oeis_a242364_c2
