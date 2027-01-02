-- corrects: oeis-a187252
import Mathlib

/-!
# A187252: the cycles themselves, and Mathar's recurrence for their number

Source: https://oeis.org/A187252
Credit: the earlier edition of this problem is by @ivillar; this edition keeps its statement of the
corrected recurrence unchanged and adds the objects the entry names.

## The entry

A187252 (offset 0) is named: number of cycles with at least 3 alternating runs in all permutations
of [n] (it is assumed that the smallest element of a cycle is in the first position). Data
0, 0, 0, 0, 2, 26, 260, 2508, 25040, 265552, 3018144, 36827872, ... The entry gives the e.g.f.
g(z) = -(1/4)*(2*z - 1 + exp(2*z) + 4*log(1-z))/(1-z). R. J. Mathar (Jul 22 2022) conjectured
the recurrence a(n) +(-2*n-3)*a(n-1) +(n+7)*(n-1)*a(n-2) +4*(-n^2+2*n+1)*a(n-3)
+4*(n-3)^2*a(n-4) = 0; it fails at n = 4 and holds from n = 5 on.

## The objects

A permutation `σ` of `Fin n` (the set [n], shifted to start at 0) is written as the product of
its cycles, `σ.cycleFactorsFinset`. Each cycle `c` is written, as the entry says, starting at its
smallest element: `cycleWord c` is the list `m, c m, c^2 m, ...` of the elements of the cycle, where
`m` is the least element of its support (Mathlib's `Equiv.Perm.toList`). The alternating runs of a
list of distinct numbers are its maximal increasing or decreasing stretches; a list of length
L >= 2 has one run more than it has interior turning points (positions where an ascent meets a
descent or a descent meets an ascent), which is `turns`, and a list of length 0 or 1 has L runs;
`altRuns` is this number. `N n` is the number of pairs (permutation of `Fin n`, one of its cycles)
in which the cycle, written from its least element, has at least 3 alternating runs -- the number
the entry names.

## Conventions

`cycleFactorsFinset` lists the cycles of length at least 2; a fixed point, written as a one-letter
list, has a single run and would never be counted, so leaving the fixed points out does not change
`N n`. For n = 0 there is one permutation and no cycle, so N 0 = 0, the entry's term at offset 0.

## What is stated

The earlier edition defines the sequence only through its e.g.f.: for any formal power series G
with 4*(1-x)*G = -(2*x - 1 + exp(2*x) + 4*log(1-x)), `a G n = n! [x^n] G`. Part (i) says that for
every such G and every n, the number of cycles with at least 3 alternating runs in all permutations
of [n] is `a G n` -- the clause the entry's name supplies and the earlier edition left out. Part
(ii) is the earlier edition's corrected recurrence (n >= 5), repeated here word for word.

## Earlier work

The name, the data, the e.g.f. and the conjecture are the OEIS entry's (A187252, by Emeric Deutsch,
and Mathar's formula line of Jul 22 2022). The e.g.f. definition and the statement of the corrected
recurrence are @ivillar's earlier edition of this problem. The enumeration of the named objects and
its identification with `a G n` are this edition's; the count behind it -- the cycles of length k
with fewer than 3 alternating runs are the unimodal ones, 2^(k-2) of the (k-1)! cycles on k points
-- is the standard argument. No public Lean formalisation of either part was found.
-/

namespace OMA.S_oeis_a187252_c2

open PowerSeries Equiv

/-- The number of interior turning points of a list: positions where the list stops increasing
and starts decreasing, or the reverse. -/
def turns {α : Type*} [LinearOrder α] : List α → ℕ
  | a :: b :: c :: t => (if (a < b ↔ b < c) then 0 else 1) + turns (b :: c :: t)
  | _ => 0

/-- The number of alternating runs of a list of distinct elements. -/
def altRuns {α : Type*} [LinearOrder α] (l : List α) : ℕ :=
  if l.length ≤ 1 then l.length else turns l + 1

/-- A cycle written starting at the least element of its support. -/
noncomputable def cycleWord {n : ℕ} (c : Perm (Fin n)) : List (Fin n) :=
  if h : c.support.Nonempty then c.toList (c.support.min' h) else []

/-- The number of cycles with at least 3 alternating runs, over all permutations of [n]. -/
noncomputable def N (n : ℕ) : ℕ :=
  ∑ σ : Perm (Fin n), (σ.cycleFactorsFinset.filter fun c => 3 ≤ altRuns (cycleWord c)).card

/-- The formal power series log(1 - x) = -Sum_{n>=1} x^n/n. -/
noncomputable def logOneSub : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then 0 else -(1 / (n : ℚ)))

/-- The sequence with exponential generating function G: a(n) = n! [x^n] G. -/
noncomputable def a (G : ℚ⟦X⟧) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n G

/-- (i) The count of the named objects is the sequence of the e.g.f.; (ii) the corrected
recurrence (n >= 5) of the earlier edition. -/
theorem main :
    (∀ G : ℚ⟦X⟧,
      (4 : ℚ) • (G * (1 - X)) = -((2 : ℚ) • X - 1 + rescale (2 : ℚ) (exp ℚ) + (4 : ℚ) • logOneSub) →
      ∀ n : ℕ, (N n : ℚ) = a G n) ∧
    (∀ G : ℚ⟦X⟧,
      (4 : ℚ) • (G * (1 - X)) = -((2 : ℚ) • X - 1 + rescale (2 : ℚ) (exp ℚ) + (4 : ℚ) • logOneSub) →
      ∀ n : ℕ, 5 ≤ n →
        a G n + (-2 * (n : ℚ) - 3) * a G (n - 1) + ((n : ℚ) + 7) * ((n : ℚ) - 1) * a G (n - 2) +
          4 * (-(n : ℚ) ^ 2 + 2 * (n : ℚ) + 1) * a G (n - 3) + 4 * ((n : ℚ) - 3) ^ 2 * a G (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a187252_c2
