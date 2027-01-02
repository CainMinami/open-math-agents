-- corrects: oeis-a058227-c2
import Mathlib

/-!
OEIS A058227, https://oeis.org/A058227.

The displayed terms and three formulas concern shortest paths from a fixed
vertex of the double-loop circulant with order \(2n^2+2n+1\) and generators
\(1, 2n+1\). The condition missing from oeis-a058227-c2 is minimal length
among walks to the same endpoint. For example, at \(n=1\) the graph is
complete, and its four paths of length one give the displayed first term.

A word in the four signed generators describes a walk from zero. For
\(n\ge 1\) those generators are distinct residues, so words correspond to
vertex walks. A shortest walk is simple. The count includes each edge once
per shortest path containing it. At \(n=0\) there are no other vertices.
The sequence is extended by zero there as in the recurrence.
-/

namespace OMA.S_oeis_a058227_c3

def order (n : ℕ) : ℕ := 2 * n ^ 2 + 2 * n + 1

def dx (d : Fin 4) : ℤ := if d = 0 then 1 else if d = 2 then -1 else 0

def dy (d : Fin 4) : ℤ := if d = 1 then 1 else if d = 3 then -1 else 0

def endpoint (n : ℕ) {k : ℕ} (p : Fin k → Fin 4) : ℤ :=
  ∑ i, (dx (p i) + (2 * (n : ℤ) + 1) * dy (p i))

def Shortest (n : ℕ) {k : ℕ} (p : Fin k → Fin 4) : Prop :=
  ∀ l < k, ∀ q : Fin l → Fin 4, ¬ Int.ModEq (order n) (endpoint n p) (endpoint n q)

noncomputable def paths (n k : ℕ) : Finset (Fin k → Fin 4) := by
  classical
  exact Finset.univ.filter (Shortest n)

noncomputable def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (order n), k * (paths n k).card

theorem main :
    (∀ n : ℕ, a n = 4 * ∑ k ∈ Finset.Icc 1 n, k * (2 ^ k - 1)) ∧
    (∀ n : ℕ, (a n : ℤ) = (8 * n - 8) * 2 ^ n - 2 * n ^ 2 - 2 * n + 8) ∧
    a 0 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a n = a (n - 1) + 4 * n * (2 ^ n - 1)) := by
  sorry

end OMA.S_oeis_a058227_c3
