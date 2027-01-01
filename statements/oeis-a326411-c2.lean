-- corrects: oeis-a326411
import Mathlib

/-!
OEIS A326411, https://oeis.org/A326411. The argument of each printed
polynomial is the number of retained pairs, not the number of guests.

We specify the triangle by inclusion-exclusion. For n ≥ 3 mark j old
edges as cuts and require every uncut edge to survive. For 0 < j < n
the guests form j paths in cyclic order. Pointing at a cut gives n
choices of starting position and a positive composition of n into j
lengths, with each cut set counted j times. Choose r nonsingleton
paths and distribute n-j extra vertices positively among them.
Each has two orientations. There are (j-1)! cyclic orders and reversal
halves the count. With no cuts only the original table survives, and
with every edge cut all cyclic orders modulo reversal are allowed.

For d = n-k, extend each marked set to d cuts, alternating by the
number added. A seating with b broken edges contributes for each
d-set containing those edges a sum over intermediate marked sets,
equal to (1-1)^(d-b). Thus precisely the seatings with b=d count once.
-/

namespace OMA.S_oeis_a326411_c2

/-- Binomial coefficient in falling-factorial form. -/
def binom (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => binom x i * (x - i) / (i+1 : ℚ)

def marked (n : ℕ) (j : ℕ) : ℚ :=
  if j = 0 then 1 else
  if j = n then (Nat.factorial (n-1) : ℚ) / 2 else
  (n : ℚ) / j * (Nat.factorial (j-1) : ℚ) / 2 *
    ∑ i ∈ Finset.range j, binom j (i+1) * binom ((n : ℚ)-j-1) i * 2^(i+1)

def table (n k : ℕ) : ℚ :=
  if k > n then 0 else
  if n < 3 then (if k = n then 1 else 0) else
  ∑ j ∈ Finset.range (n-k+1),
    (-1 : ℚ)^(n-k-j) * binom ((n : ℚ)-j) (n-k-j) * marked n j

def fourth (x : ℚ) := 25/24*x^4+23/12*x^3-169/24*x^2+85/12*x-3
def fifth (x : ℚ) := 26/15*x^5+25/6*x^4-83/6*x^3+221/6*x^2-299/10*x+13
def sixth (x : ℚ) := 707/240*x^6+2037/240*x^5-413/16*x^4+2233/16*x^3-
  2777/15*x^2+3739/20*x-57

theorem main : (∀ n : ℕ, 5 < n → table n (n-4) = fourth (↑(n-4 : ℕ))) ∧
    (∀ n : ℕ, 5 < n → table n (n-5) = fifth (↑(n-5 : ℕ))) ∧
    (∀ n : ℕ, 6 < n → table n (n-6) = sixth (↑(n-6 : ℕ))) := by sorry

end OMA.S_oeis_a326411_c2
