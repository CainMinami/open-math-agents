-- corrects: oeis-a200216
import Mathlib

/-!
OEIS A200216, https://oeis.org/A200216, Mathar's two conjectures.
Index zero here denotes OEIS index one. We enumerate the full Danilov
Pell family, not all Hall pairs. The sign of e is selected so that
t = (e+57)/125 is integral. The x coordinate is 5(25t-12)²-1.
The generating function is stated coefficientwise after multiplication
by (1-z)(1+1860498z+z²)(1-3461452808002z+z²).
Its numerator is the expansion of
(8184(1-z)²(1-3461452808002z+z²) + 7(1+1860498z+z²)(1-3461452808002z+z²)
+ 930249(1-z)²(1+1860498z+z²))/10.
-/

namespace OMA.S_oeis_a200216_c2

def Danilov (x : ℤ) : Prop :=
  ∃ e f : ℤ, e^2 + 1 = 125*f^2 ∧ e % 125 = 68 ∧ 5*(x+1) = (e-3)^2

def coeff (a : ℕ → ℤ) (n k : ℕ) : ℤ := if k ≤ n then a (n-k) else 0

def numerator : ℕ → ℤ
  | 0 => 93844
  | 1 => -2835102921279376
  | 2 => -4502352858656428936
  | 3 => -2835102921279376
  | 4 => 93844
  | _ => 0

theorem main : ∃ a : ℕ → ℤ, StrictMono a ∧ (∀ x, Danilov x ↔ ∃ n, a n = x) ∧
    (∀ n, ∃ y : ℤ, 0 < |a n ^ 3 - y ^ 2| ∧ |a n ^ 3 - y ^ 2| ^ 2 < a n) ∧
    (∀ n, a (n+5) = 3461450947505*a (n+4) + 6440022564931157490*a (n+3)
      - 6440022564931157490*a (n+2) - 3461450947505*a (n+1) + a n) ∧
    (∀ n, a n - 3461450947505*coeff a n 1 - 6440022564931157490*coeff a n 2
      + 6440022564931157490*coeff a n 3 + 3461450947505*coeff a n 4
      - coeff a n 5 = numerator n) := by sorry

end OMA.S_oeis_a200216_c2
