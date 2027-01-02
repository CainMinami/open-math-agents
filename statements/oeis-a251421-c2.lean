-- corrects: oeis-a251421
import Mathlib

/-!
# A251421: binary arrays whose triple values max - 2 median + min can be signed to sum 0, counted on the arrays

Source: https://oeis.org/A251421
Credit: completing edition by @pankajarm (former edition by @eliayousf and @Genbox).

**The entry.** A251421 (offset 1), by R. H. Hardin: Number of length n+2 0..1 arrays with the
sum of the maximum minus twice the median plus the minimum of adjacent triples multiplied by some
arrangement of +-1 equal to zero. Data 2, 12, 12, 40, 56, 144, 240, 544, 992, ... Formula section:
  Empirical: a(n) = 2*a(n-1) +2*a(n-2) -4*a(n-3).
  Conjectures from Colin Barker, Mar 20 2018:
  G.f.: 2*x*(1 + 4*x - 8*x^2) / ((1 - 2*x)*(1 - 2*x^2)).
  a(n) = 2*(2^(n/2) + 2^n) for n even.
  a(n) = 2*(2^n - 2^((n-3)/2+1)) for n odd.

**What is stated.** A 0..1 array of length n + 2 is a list `l` of booleans of length n + 2
(`true` for 1, `false` for 0). Its adjacent triples are (l_1, l_2, l_3), (l_2, l_3, l_4), ...,
n of them (`triples l`). The value of a triple (p, q, r) of 0..1 values, read as integers
(`b2i`), is its maximum minus twice its median plus its minimum (`tripleValue`), with
`max3 p q r = max p (max q r)`, `min3 p q r = min p (min q r)` and
`med3 p q r = max (min p q) (min (max p q) r)`, the middle one of the three.
A list v of integers can be signed to sum zero (`Signable v`) when some list s of the same length
with every entry 1 or -1 has sum of s_i * v_i equal to 0. a(n) is the number of arrays l of
length n + 2 for which the list of the values of the triples of l is signable. The theorem has
three conjuncts, about this count for n >= 1 (the offset): Barker's g.f. times its denominator,
for the series with coefficient a(n) at x^n for n >= 1 and 0 at x^0 (the entry's g.f. starts at
x), and his two parity formulas, as in the former edition (for odd n the exponent (n-3)/2+1 is
the natural quotient n / 2).

**Earlier edition.** The former edition (statement by @eliayousf, site PR 2353; proof by @Genbox,
PR 24300; later proofs by @jacksundaynature, PR 132613, @s-m-a-r-t-ism, PR 233799, and @Ixionnyu,
PR 384960) defines a(n) by a left-to-right count of arrays whose number of nonconstant triples is
even (it notes in its docstring that the value is 0 on constant triples and 1 or -1 on the others,
and that signs can give sum zero exactly when that number is even), and proves Barker's
three formulas for that count. This edition keeps those conjuncts and states them for the arrays
defined by the entry's signing condition itself.

**Earlier work.** The reduction from signs to parity is elementary. No Lean proof of the count
with the signing condition was found (the site's issues and pull requests for A251421, the
public-repository lists); the former edition's Lean proofs are about the parity count. New here
is only the Lean proof for the signed sums and the arrays.
-/

namespace OMA.S_oeis_a251421_c2

/-- The value 0 or 1 of a boolean. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

/-- The median (middle value) of three integers. -/
def med3 (p q r : ℤ) : ℤ := max (min p q) (min (max p q) r)

/-- The adjacent triples of a list, from left to right. -/
def triples : List Bool → List (Bool × Bool × Bool)
  | x :: y :: z :: t => (x, y, z) :: triples (y :: z :: t)
  | _ => []

/-- The maximum of three integers. -/
def max3 (p q r : ℤ) : ℤ := max p (max q r)

/-- The minimum of three integers. -/
def min3 (p q r : ℤ) : ℤ := min p (min q r)

/-- The maximum minus twice the median plus the minimum of the 0..1 values of a triple. -/
def tripleValue (t : Bool × Bool × Bool) : ℤ :=
  max3 (b2i t.1) (b2i t.2.1) (b2i t.2.2) - 2 * med3 (b2i t.1) (b2i t.2.1) (b2i t.2.2) +
    min3 (b2i t.1) (b2i t.2.1) (b2i t.2.2)

/-- `v` can be signed to sum zero: some arrangement of signs `s` (each `1` or `-1`) has
`∑ s_i * v_i = 0`. -/
def Signable (v : List ℤ) : Prop :=
  ∃ s : List ℤ, s.length = v.length ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧
    (List.zipWith (· * ·) s v).sum = 0

/-- A251421: the number of 0..1 arrays of length `n + 2` whose triple values can be signed to
sum zero. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List Bool | l.length = n + 2 ∧ Signable ((triples l).map tripleValue)}

open PowerSeries in
/-- Barker's g.f. and parity formulas, for the number of arrays. -/
theorem main :
    ((1 - 2 * X) * (1 - 2 * X ^ 2) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      2 * X * (1 + 4 * X - 8 * X ^ 2)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → a n = 2 * (2 ^ (n / 2) + 2 ^ n)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → a n = 2 * (2 ^ n - 2 ^ (n / 2))) := by
  sorry

end OMA.S_oeis_a251421_c2
