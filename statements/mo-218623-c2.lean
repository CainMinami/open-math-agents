-- corrects: mo-218623
import Mathlib

/-!
https://mathoverflow.net/questions/218623
Exact sparse dynamic programming for a finite list of positive generators.
Each update scans the old table once, inserting one correction per old row
and immediately combining collisions. Even intermediate accumulators have
at most τ(L) rows for any positive common multiple L. Linear searches thus
cost at most τ(L) key comparisons per insertion. This is useful for shared
factors but does not promise a polynomial worst case for coprime inputs.
-/

namespace OMA.S_mo_218623_c2

abbrev Table := List (ℕ × ℤ)

def addRow (d : ℕ) (c : ℤ) : Table → Table
  | [] => [(d,c)]
  | (e,b) :: t => if d = e then (e,b+c) :: t else (e,b) :: addRow d c t

def update (a : ℕ) (t : Table) : Table :=
  t.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) t

def table (xs : List ℕ) : Table := xs.foldl (fun t a => update a t) [(1,1)]

def density (xs : List ℕ) : ℚ :=
  1 - ((table xs).map fun p => (p.2 : ℚ) / p.1).sum

def multiples (xs : List ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ a ∈ xs, a ∣ n}

def bounded (L : ℕ) (t : Table) : Prop :=
  (t.map Prod.fst).Nodup ∧ t.length ≤ L.divisors.card

open Classical in
open Filter in
theorem main : ∀ xs : List ℕ, (∀ a ∈ xs, 0 < a) →
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun i => (i+1) ∈ multiples xs)).card : ℝ) / N)
      atTop (nhds (density xs : ℝ)) ∧
    ∀ L : ℕ, 0 < L → (∀ a ∈ xs, a ∣ L) →
      (∀ ys : List ℕ, ys <+: xs → bounded L (table ys)) ∧
      ∀ (ys : List ℕ) (a : ℕ), ys ++ [a] <+: xs →
        ∀ s : Table, s <+: table ys →
          bounded L (s.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) (table ys)) := by sorry

end OMA.S_mo_218623_c2
