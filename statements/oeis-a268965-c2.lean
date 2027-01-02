-- corrects: oeis-a268965
import Mathlib

/-!
# A268965: two-column arrays with at most one pair summing to two

Source: https://oeis.org/A268965
Credit: @KoaOkano (the parent statement `oeis-a268965`, whose theorem and definitions are kept
below)

A268965: "Number of n X 2 0..2 arrays with some element plus some horizontally or antidiagonally
adjacent neighbor totalling two not more than once" (offset 1: 9, 60, 336, 1728, ...). The entry
gives the empirical recurrence `a(n) = 8 a(n-1) - 16 a(n-2)`; Colin Barker conjectured (Jan 17
2019) the generating function `3x(3-4x)/(1-4x)^2` and `a(n) = 4^(n-1) (6n+3)`.

Scope: the parent defines `a` by a suffix recursion `count` on words of length `2n` and states the
three formulas. It never defines the arrays, so the link between `count` and the arrays is only in
its docstring. The last conjunct of `main` supplies that clause: for every `n >= 1` the number of
arrays of the name is `a n`.

Conventions. An `n X 2` array with entries `0..2` is `A : Fin n → Fin 2 → Fin 3`. Its horizontal
pairs are `(A i 0, A i 1)`; its antidiagonal pairs are `(A i 1, A (i+1) 0)`, the right entry of a
row and the left entry of the next row. `hPairs A` and `dPairs A` count the pairs of each kind whose
entries sum to `2`, and the array is counted when their total is at most `1`. The entry starts at
`n = 1`; the parent sets `a 0 = 0`, so the count is stated for `n >= 1`.

Earlier work: the parent proof (upstream `proofs/oeis-a268965.lean`) is reused for the first three
conjuncts.
-/

namespace OMA.S_oeis_a268965_c2
open PowerSeries

abbrev Color := Fin 3
def colors : List Color := [0, 1, 2]

/-- Number of suffixes with k more cells, previous color x, and exactly j matching edges. -/
def count : ℕ → Color → ℕ → ℕ
  | 0, _, j => if j=0 then 1 else 0
  | k+1, x, j => (colors.map fun y =>
      if x.val + y.val = 2 then
        match j with
        | 0 => 0
        | m+1 => count k y m
      else count k y j).sum

def a : ℕ → ℕ
  | 0 => 0
  | n+1 => (colors.map fun x => count (2*n+1) x 0 + count (2*n+1) x 1).sum

/-- Horizontal pairs `(A i 0, A i 1)` of an `n X 2` array whose entries sum to `2`. -/
def hPairs {n : ℕ} (A : Fin n → Fin 2 → Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (A i 0).val + (A i 1).val = 2).card

/-- Antidiagonal pairs `(A i 1, A (i+1) 0)` of an `n X 2` array whose entries sum to `2`. -/
def dPairs {n : ℕ} (A : Fin n → Fin 2 → Fin 3) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.2.val = p.1.val + 1 ∧ (A p.1 1).val + (A p.2 0).val = 2).card

/-- The `n X 2` arrays with entries `0..2` with at most one such pair. -/
def arrays (n : ℕ) : Set (Fin n → Fin 2 → Fin 3) :=
  {A | hPairs A + dPairs A ≤ 1}

theorem main :
    (∀ n : ℕ, a (n+3)+16*a (n+1)=8*a (n+2)) ∧
    ((1-4*X)^2*(PowerSeries.mk (fun n => (a n : ℚ))) = 3*X*(3-4*X)) ∧
    (∀ n : ℕ, a (n+1) = 4^n*(6*n+9)) ∧
    ∀ n : ℕ, 1 ≤ n → (arrays n).ncard = a n := by
  sorry

end OMA.S_oeis_a268965_c2
