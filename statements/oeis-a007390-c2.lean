-- corrects: oeis-a007390
import Mathlib

/-!
# A007390: strict (-1)st-order maximal independent sets in cycle graphs

Source: https://oeis.org/A007390 and Richard J. Yanco's letter to N. J. A. Sloane,
April 17, 1994, pp. 1-3 (https://oeis.org/A007380/a007380.pdf), and Sean A. Irvine
(January 2, 2018) and Colin Barker (June 14, 2019).

Parent issue: `statements/oeis-a007390.lean` (PR #41715, flagged 2026-12-15;
`Credit: @rgoldman73-dev`) defines `a n := lucas n - b n` directly from Irvine's formula
without defining independent sets of the cycle graph `C_n` or proving that the count of
strict `(-1)`st-order maximal independent sets equals `lucas n - b n`. As the open review flag
notes, Barker's generating function and recurrence follow directly once `a n` is already given
by `lucas n - b n`.

What is stated here (in `theorem main`):
1. Parent statement verbatim:
   - `((1 - X)^2 * (1 + X)^2 * (1 - X - X^2) * mk a = X^4 * (4 + X - 2 * X^2 - X^3))` in `PowerSeries ℤ`;
   - `∀ n > 7, a n = a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 3 * a (n - 4) + a (n - 5) + a (n - 6)`.
2. Graph-counting theorem on `SimpleGraph.cycleGraph n` (nonempty, non-maximum independent sets,
   matching Yanco's definition of strict `(-1)`st-order maximal independent sets on p. 2 of the
   1994 letter: independent sets excluding the empty set and the maximum independent sets):
   - for all `n ≥ 3`, the total number of independent sets of `C_n` is `lucas n`;
   - for all `n ≥ 3`, the maximum cardinality of an independent set of `C_n` is `n / 2`, and the
     number of independent sets of cardinality `n / 2` is `2` if `n` is even and `n` if `n` is odd;
   - for all `n ≥ 1`, the number `strictIndepCount n` of nonempty non-maximum independent sets of
     `SimpleGraph.cycleGraph n` satisfies `(strictIndepCount n : ℤ) = a n`;
   - Barker's generating function and recurrence hold directly for `fun n => (strictIndepCount n : ℤ)`
     (with `strictIndepCount 0 = 0`, matching OEIS offset 1).

Conventions: `SimpleGraph.cycleGraph n` is loopless on `Fin n`. For `n = 1` the single vertex forms
the unique maximum independent set, so `strictIndepCount 1 = 0`, matching `a 1 = 0`; for `n = 2`,
`cycleGraph 2` is `K_2` with two size-1 maximum independent sets, so `strictIndepCount 2 = 0`,
matching `a 2 = 0`. Note that Yanco's letter treats `C_1` as having 0 maximum independent sets and
1 empty set (`1 - 1 = 0`), giving the same value `0` at `n = 1`.
Not covered: higher-order (`k ≥ 1`) maximal independent sets (A007391-A007394) or path graphs
(A007380-A007389).

Credit: @rgoldman73-dev, @yhay81
-/

namespace OMA.S_oeis_a007390_c2

/-- Lucas numbers `L(n) = 2 F(n + 1) - F(n)`. -/
def lucas (n : ℕ) : ℤ := 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n

/-- Sean A. Irvine's correction term `b(n)`. -/
def b (n : ℕ) : ℤ :=
  if n = 0 then 2 else if n = 1 then 1 else if n % 2 = 0 then 3 else (n : ℤ) + 1

/-- Irvine's closed form for A007390. -/
def a (n : ℕ) : ℤ := lucas n - b n

/-- `S` is an independent set of `SimpleGraph.cycleGraph n`. -/
def IsCycleIndep (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ (SimpleGraph.cycleGraph n).Adj u v

instance (n : ℕ) (S : Finset (Fin n)) : Decidable (IsCycleIndep n S) := by
  unfold IsCycleIndep
  infer_instance

/-- All independent sets of `SimpleGraph.cycleGraph n`. -/
def cycleIndepSets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsCycleIndep n)

/-- Independent sets of `SimpleGraph.cycleGraph n` of cardinality `k`. -/
def cycleIndepOfCard (n k : ℕ) : Finset (Finset (Fin n)) :=
  (cycleIndepSets n).filter fun S => S.card = k

/-- Number of strict `(-1)`st-order maximal independent sets of `C_n`: nonempty independent sets
of cardinality strictly below the independence number `max_{S indep} |S|` (and `0` for `n = 0`,
matching OEIS offset 1). -/
def strictIndepCount (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let alpha := (cycleIndepSets n).sup Finset.card
    ((cycleIndepSets n).filter fun S => S.Nonempty ∧ S.card < alpha).card

open PowerSeries in
theorem main :
    ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) * mk a =
      (X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 3 * a (n - 4)
      + a (n - 5) + a (n - 6)) ∧
    (∀ n : ℕ, 3 ≤ n → ((cycleIndepSets n).card : ℤ) = lucas n) ∧
    (∀ n : ℕ, 3 ≤ n → (cycleIndepSets n).sup Finset.card = n / 2 ∧
      (cycleIndepOfCard n (n / 2)).card = if Even n then 2 else n) ∧
    (∀ n : ℕ, 1 ≤ n → (strictIndepCount n : ℤ) = a n) ∧
    (let f : ℕ → ℤ := fun n => (strictIndepCount n : ℤ)
     ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) * mk f =
        (X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) : PowerSeries ℤ)) ∧
     (∀ n : ℕ, 7 < n → f n = f (n - 1) + 3 * f (n - 2) - 2 * f (n - 3) - 3 * f (n - 4)
        + f (n - 5) + f (n - 6))) := by
  sorry

end OMA.S_oeis_a007390_c2
