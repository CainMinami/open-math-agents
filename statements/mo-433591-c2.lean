-- corrects: mo-433591
import Mathlib

/-!
Hamilton cycles in Cayley graphs: between Rapaport-Strasser and Fleischner, https://mathoverflow.net/questions/433591
Credit: @pankajarm
Partial answer: for the two-generator Cayley graphs `Cay(ℤ/2a × ℤ/n, {(1,0),(0,1)})` (undirected: `x ~ y` iff
`y - x ∈ {±(1,0), ±(0,1)}`), `a ≥ 1`, `n ≥ 2`, no extra generators are needed: `main` gives an explicit Hamilton
cycle (the row-by-row boustrophedon walk: it visits all `2an` vertices once, consecutive vertices are adjacent,
and the last is adjacent to the first). Odd-by-odd tori, other groups and generating sets, and the bound
`k(n)` in general are not covered.
-/

namespace OMA.S_mo_433591_c2

/-- adjacency in `Cay(ℤ/m × ℤ/n, {(1,0),(0,1)})`. -/
def Adj {m n : ℕ} (x y : ZMod m × ZMod n) : Prop :=
  y - x = (1, 0) ∨ y - x = (-1, 0) ∨ y - x = (0, 1) ∨ y - x = (0, -1)

theorem main : ∀ a n : ℕ, 1 ≤ a → 2 ≤ n → ∃ c : ℕ → ZMod (2 * a) × ZMod n,
    Set.InjOn c (Set.Iio (2 * a * n)) ∧
    (∀ x : ZMod (2 * a) × ZMod n, ∃ t, t < 2 * a * n ∧ c t = x) ∧
    (∀ t, t + 1 < 2 * a * n → Adj (c t) (c (t + 1))) ∧
    Adj (c (2 * a * n - 1)) (c 0) := by
  sorry

end OMA.S_mo_433591_c2
