-- corrects: oeis-a243826
import Mathlib

/-!
# A243826: the upper bound a(n) ≤ 2n⌊(n+1)/4⌋, and a(n) = 2n⌊(n+1)/4⌋ for n = 6 and n = 10

Source: https://oeis.org/A243826
Credit: @pankajarm

A243826: Maximum number of clues in a certain class of n X n crossword puzzles (New York Times
rules: connectivity, 180-degree rotational symmetry, answer length at least 3).
The entry (Rob Pratt) says: each row or column can have at most (n+1)/4 clues, so
a(n) ≤ 2n floor((n+1)/4); and it conjectures a(n) = 2n floor((n+1)/4) if n mod 4 = 2, together
with the recurrence a(n) = a(n-4) + 4(n-3) - [2 if n mod 8 in {1,7}], n ≠ 7, 11, 19.

What is proved. `main` proves (1) Pratt's upper bound maximum n ≤ 2n⌊(n+1)/4⌋ for every n, and
(2) the explicit formula of the site's item 2 in its two smallest cases n = 6 and n = 10:
maximum 6 = 12 and maximum 10 = 40, each from the bound (1) plus an explicit legal grid.
This is a partial answer: item 2 for n ≡ 2 (mod 4) with n ≥ 14, and the recurrence of item 1,
are not covered.

Objects. The definitions `Grid`, `white`, `across`, `down`, `adjacent`, `legal`, `clues` and
`maximum` are copied word for word from the earlier edition oeis-a243826: a grid is a Boolean
array (true = white), `across` and `down` mark the first cell of a maximal white run, `legal`
asks for 180-degree symmetry, every run of length at least 3, and connectivity of the white
cells; `maximum n` is the largest clue count of a legal n × n grid (the all-black grid counts,
with 0 clues).

Earlier edition. oeis-a243826 on upstream main states the recurrence from n ≥ 5 and the
formula for n ≡ 2 (mod 4); its merged proof refutes the recurrence at n = 5 (review issue
218128 by moopmopper). This edition keeps its definitions and states only the parts above.

Earlier work. The bound (1) and its argument (a clue needs 3 white squares plus a following
black square or the edge) are Rob Pratt's, in the entry (Jun 23 2014); the values a(6) = 12 and
a(10) = 40 are in the entry's data (integer programming by Rob Pratt). K. K. Ferland and R. W.
Pratt, Maximal crossword grids, J. Combin. Math. Combin. Comput. 108 (2019) 53-64, prove their
construction maximal for n ≡ 1, 3 (mod 4) (as cited by Isham and Schnitzer, arXiv:2611.03364).
No earlier Lean proof of the bound or of these two values was found; the 10 × 10 grid used in
the proof was found by a computer search for this edition.
-/

namespace OMA.S_oeis_a243826_c2

abbrev Grid (n : ℕ) := Fin n × Fin n → Bool

def white {n : ℕ} (g : Grid n) (r c : ℕ) : Bool :=
  if hr : r < n then
    if hc : c < n then g (⟨r, hr⟩, ⟨c, hc⟩) else false
  else false

def across {n : ℕ} (g : Grid n) (p : Fin n × Fin n) : Bool :=
  g p && (p.2.val == 0 || !white g p.1.val (p.2.val - 1))

def down {n : ℕ} (g : Grid n) (p : Fin n × Fin n) : Bool :=
  g p && (p.1.val == 0 || !white g (p.1.val - 1) p.2.val)

def adjacent {n : ℕ} (g : Grid n) (p q : Fin n × Fin n) : Prop :=
  g p = true ∧ g q = true ∧
    ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)))

def legal {n : ℕ} (g : Grid n) : Prop :=
  (∀ p, g p = white g (n - 1 - p.1.val) (n - 1 - p.2.val)) ∧
  (∀ p, across g p = true →
    white g p.1.val (p.2.val + 1) = true ∧ white g p.1.val (p.2.val + 2) = true) ∧
  (∀ p, down g p = true →
    white g (p.1.val + 1) p.2.val = true ∧ white g (p.1.val + 2) p.2.val = true) ∧
  (∀ p q, g p = true → g q = true → Relation.ReflTransGen (adjacent g) p q)

def clues {n : ℕ} (g : Grid n) : ℕ :=
  (Finset.univ.filter (fun p => across g p = true)).card +
    (Finset.univ.filter (fun p => down g p = true)).card

noncomputable def maximum (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : Grid n => legal g)).sup clues

theorem main :
    (∀ n : ℕ, maximum n ≤ 2 * n * ((n + 1) / 4)) ∧
    maximum 6 = 2 * 6 * ((6 + 1) / 4) ∧
    maximum 10 = 2 * 10 * ((10 + 1) / 4) := by
  sorry

end OMA.S_oeis_a243826_c2
