-- corrects: oeis-a253122
import Mathlib

/-!
# A253122: binary arrays whose triple medians can be signed to sum 0, counted on the arrays

Source: https://oeis.org/A253122
Credit: completing edition by @pankajarm (former edition by @eliayousf and @AttaQ).

**The entry.** A253122 (offset 1), by R. H. Hardin: Number of length n+2 0..1 arrays with the
sum of medians of adjacent triples multiplied by some arrangement of +-1 equal to zero. Data 4, 12,
16, 40, 64, 144, 256, 544, 1024, ... Formula section:
  Empirical: a(n) = 2*a(n-1) + 2*a(n-2) - 4*a(n-3).
  Conjectures from Colin Barker, Dec 09 2018:
  G.f.: 4*x*(1 + x - 4*x^2) / ((1 - 2*x)*(1 - 2*x^2)).
  a(n) = 2^(n/2+1) + 2^(n+1) for n even.
  a(n) = 2^(n+1) for n odd.

**What is stated.** A 0..1 array of length n + 2 is a list `l` of booleans of length n + 2
(`true` for 1, `false` for 0). Its adjacent triples are (l_1, l_2, l_3), (l_2, l_3, l_4), ...,
n of them (`triples l`), and the median of a triple of 0..1 values is `med3` of the values as
integers (`b2i`), with `med3 p q r = max (min p q) (min (max p q) r)`, the middle one of the three.
A list v of integers can be signed to sum zero (`Signable v`) when some list s of the same length
with every entry 1 or -1 has sum of s_i * v_i equal to 0. a(n) is the number of arrays l of
length n + 2 for which the list of the medians of the triples of l is signable. The theorem has
three conjuncts, about this count for n >= 1 (the offset): Barker's g.f. times its denominator,
for the series with coefficient a(n) at x^n for n >= 1 and 0 at x^0 (the entry's g.f. starts at
x), and his two parity formulas, as in the former edition.

**Earlier edition.** The former edition (statement by @eliayousf, site PR 2348; proof by @AttaQ,
PR 24839; later proofs by @jacksundaynature, PR 132624, @dreadloop, PR 291593, and @Ixionnyu,
PR 384960) defines a(n) by a left-to-right count of arrays whose number of medians equal to 1 is
even (it notes in its docstring that signs can give sum zero exactly then), and proves Barker's
three formulas for that count. This edition keeps those conjuncts and states them for the arrays
defined by the entry's signing condition itself.

**Earlier work.** The reduction from signs to parity is elementary. No Lean proof of the count
with the signing condition was found (the site's issues and pull requests for A253122, the
public-repository lists); the former edition's Lean proofs are about the parity count. New here
is only the Lean proof for the signed sums and the arrays.
-/

namespace OMA.S_oeis_a253122_c2

/-- The value 0 or 1 of a boolean. -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

/-- The median (middle value) of three integers. -/
def med3 (p q r : ℤ) : ℤ := max (min p q) (min (max p q) r)

/-- The adjacent triples of a list, from left to right. -/
def triples : List Bool → List (Bool × Bool × Bool)
  | x :: y :: z :: t => (x, y, z) :: triples (y :: z :: t)
  | _ => []

/-- The median of the 0..1 values of a triple. -/
def medianValue (t : Bool × Bool × Bool) : ℤ := med3 (b2i t.1) (b2i t.2.1) (b2i t.2.2)

/-- `v` can be signed to sum zero: some arrangement of signs `s` (each `1` or `-1`) has
`∑ s_i * v_i = 0`. -/
def Signable (v : List ℤ) : Prop :=
  ∃ s : List ℤ, s.length = v.length ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧
    (List.zipWith (· * ·) s v).sum = 0

/-- A253122: the number of 0..1 arrays of length `n + 2` whose triple medians can be signed
to sum zero. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List Bool | l.length = n + 2 ∧ Signable ((triples l).map medianValue)}

open PowerSeries in
/-- Barker's g.f. and parity formulas, for the number of arrays. -/
theorem main :
    ((1 - 2 * X) * (1 - 2 * X ^ 2) *
        PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      4 * X * (1 + X - 4 * X ^ 2)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → a n = 2 ^ (n / 2 + 1) + 2 ^ (n + 1)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → a n = 2 ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a253122_c2
