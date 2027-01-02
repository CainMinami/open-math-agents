-- corrects: oeis-a224342
import Mathlib

/-!
The published tables A224341 and A224342 are proposed to count compositions into each other’s parts. This statement asks for mutually generating sequences extending the displayed prefixes through the first disputed term. A disproof refutes the full source statement.

Source: https://oeis.org/A224342 (CC BY-SA 4.0).

What was corrected (review issue #293137, following #184932): the 16th DATA term of A224342 is
printed as 5604, but the number of ordered compositions of 16 with parts 1, 2, 4, 7, 13 (the terms
of A224341 up to 16) is 5603; the printed 5604 also counts the one-part composition 16, and 16 is
not a term of A224341. The previous edition `oeis-a224342` pinned 5604 and the merged disproof
refutes only that entry. Here the last entry of `tableB` is 5603; `count`, `transform`, `tableA`,
`reciprocalTables` and `main` are unchanged.
-/

namespace OMA.S_oeis_a224342_c2

open Filter Topology
open scoped Classical

/-- Split a positive ordered composition at its first part. -/
noncomputable def count (allowed : Set ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i : Fin (n+1),
      if i.val+1 ∈ allowed then count allowed (n-i.val) else 0
termination_by n => n
decreasing_by omega

/-- Index zero here is the source's first positive input. -/
noncomputable def transform (s : ℕ → ℕ) (j : ℕ) : ℕ :=
  count (Set.range s) (j+1)

def tableA : Fin 6 → ℕ := ![1,2,4,7,13,25]
def tableB : Fin 16 → ℕ := ![1,2,3,6,10,18,32,57,101,179,318,564,1002,1778,3157,5603]

/-- Existence of any mutually counting sequences extending the source data
through the first obstruction. -/
def reciprocalTables : Prop := ∃ a b : ℕ → ℕ,
  (∀ i : Fin 6, a i = tableA i) ∧ (∀ i : Fin 16, b i = tableB i) ∧
  transform a = b ∧ transform b = a

theorem main : reciprocalTables := by sorry

end OMA.S_oeis_a224342_c2
