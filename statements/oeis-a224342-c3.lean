-- corrects: oeis-a224342-c2
import Mathlib

/-!
OEIS A224341 and A224342 conjecture that there exists a unique pair of sequences `(A, B)` of
positive integers (up to exchanging `A` and `B`, excluding constant pairs) such that `B(n)`
counts the ordered compositions of `n` whose parts belong to the set of values of `A` and `A(n)`
counts the ordered compositions of `n` whose parts belong to the set of values of `B` for all
`n ≥ 1`.

Source: https://oeis.org/A224342 and https://oeis.org/A224341 (CC BY-SA 4.0).

This statement reuses `count` and `transform` from `oeis-a224342-c2`.

What was missing in `oeis-a224342-c2`:
1. `oeis-a224342-c2` stated only existence of a pair extending finite prefixes and omitted the
   uniqueness claim, leaving both sequences unconstrained beyond those prefixes. Here we add the
   complete classification of all solutions `(a', b') : (ℕ → ℕ) × (ℕ → ℕ)` to
   `transform a' = b' ∧ transform b' = a'`: every solution is either `(0, 0)`, `(1, 1)`,
   `(a, b)`, or `(b, a)`. In particular, `(a, b)` is the unique non-constant solution pair up to
   exchange, and is completely determined at every index.
2. `tableA` is extended from 6 terms to all 19 published DATA terms of OEIS A224341, and
   `tableB` is extended from 16 terms to all 20 displayed positions of OEIS A224342 (keeping
   the 15 exact published terms and using the corrected counts `5603, 9947, 17656, 31342, 55635`
   at positions 16–20, where the published entry prints `5604, 9949, 17661, 31352, 55657` due to
   erroneously including `16` as a part of A224341).
-/

namespace OMA.S_oeis_a224342_c3

open scoped Classical

/-- Number of ordered compositions of `n` into positive parts belonging to `allowed`,
computed by splitting a positive composition at its first part. -/
noncomputable def count (allowed : Set ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1),
      if i.val + 1 ∈ allowed then count allowed (n - i.val) else 0
termination_by n => n
decreasing_by omega

/-- INVERT transform of the characteristic function of `Set.range s`, shifted so that
index `j` corresponds to compositions of `j + 1`. -/
noncomputable def transform (s : ℕ → ℕ) (j : ℕ) : ℕ :=
  count (Set.range s) (j + 1)

/-- All 19 published DATA terms of OEIS A224341. -/
def tableA : Fin 19 → ℕ :=
  ![1, 2, 4, 7, 13, 25, 46, 86, 161, 301, 562, 1051, 1964, 3670, 6859, 12819, 23956, 44772, 83673]

/-- All 20 displayed positions of OEIS A224342, with positions 16–20 corrected to the true
composition counts for parts in A224341. -/
def tableB : Fin 20 → ℕ :=
  ![1, 2, 3, 6, 10, 18, 32, 57, 101, 179, 318, 564, 1002, 1778, 3157, 5603, 9947, 17656, 31342,
    55635]

/-- Existence and uniqueness (up to exchange and constant solutions) of the mutually
composition-counting pair `(a, b)` of positive-integer sequences matching `tableA` and `tableB`. -/
def uniqueReciprocalPair : Prop :=
  ∃ a b : ℕ → ℕ,
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
    (∀ i : Fin 19, a i = tableA i) ∧
    (∀ i : Fin 20, b i = tableB i) ∧
    transform a = b ∧ transform b = a ∧
    (∀ a' b' : ℕ → ℕ, transform a' = b' → transform b' = a' →
      (a' = (fun _ => 0) ∧ b' = (fun _ => 0)) ∨
      (a' = (fun _ => 1) ∧ b' = (fun _ => 1)) ∨
      (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))

theorem main : uniqueReciprocalPair := by sorry

end OMA.S_oeis_a224342_c3
