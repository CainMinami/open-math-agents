-- corrects: oeis-a334745
import Mathlib

/-!
# Odd positions of the diagonal-sum square spiral (OEIS A334745 and A247976)

Sources: Alec Jones and Peter Kagey, OEIS A334745, https://oeis.org/A334745;
Kival Ngaokrajang, OEIS A247976, https://oeis.org/A247976, including G. C. Greubel's
row recurrence (Feb 18 2022). OEIS Foundation, CC BY-SA 4.0.

Parent issue: `statements/oeis-a334745.lean` (PR #42669, flagged 2026-12-15;
`Credit: @jatin6`) states only `(spiral r).IsPrefix (rows (2 * r + 1))` between two
derived models (`wave`/`spiral` and Greubel's `table`/`rows`), without defining the
actual square spiral in `ℤ²` or proving that the diagonal-sum recurrence on the spiral
produces `spiral r` at the odd positions `a(2n - 1)` (0-based `a334745 (2 * n)`).

What is stated here (in `theorem main`):
1. Parent statement verbatim: `∀ r : ℕ, (spiral r).IsPrefix (rows (2 * r + 1))`.
2. Actual diagonal-sum square spiral (`spiralPos : ℕ → ℤ × ℤ` and `a334745 : ℕ → ℕ`,
   0-based so `a334745 n = A334745(n + 1)`):
   - `spiralPos` starts at `(0, 0)` and advances counterclockwise one unit step at a time
     along the integer square spiral (matching `(A174344, A274923)` with opposite y-sign
     convention, or counterclockwise spiral R, U, L, D);
   - `a334745 0 = 1`, `a334745 1 = 1`, and for every `k ≥ 2`, `a334745 k` is the sum of
     `a334745 j` over all earlier indices `j < k` whose spiral positions are diagonally
     adjacent (`|x_j - x_k| = 1 ∧ |y_j - y_k| = 1`);
   - for every `r : ℕ`, the first `1 + 2 * r * (r + 1)` even-indexed (1-based odd-position)
     terms `(List.range (1 + 2 * r * (r + 1))).map (fun n => a334745 (2 * n))` equal `spiral r`;
   - for every `n : ℕ` and every `m : ℕ` with `n < (rows m).length`,
     `a334745 (2 * n) = (rows m)[n]`, settling the conjecture `A334745(2n - 1) = A247976(n)`
     for Greubel's recurrence of A247976.
3. Exact binomial closed forms for both models:
   - `wave r u v = if u.natAbs + v.natAbs = r then r.choose u.natAbs else 0`;
   - for `r ≥ 1` and `j < 2 * r`, `table (2 * r) j = r.choose (j % r)`;
   - for `r : ℕ` and `j < 2 * r + 1`,
     `table (2 * r + 1) j = if j < r then r.choose j else (r + 1).choose (j - r)`.
   - exact tail identity: `rows (2 * r + 1) = spiral r ++ (List.range r).map (fun j => (r + 1).choose (j + 1))`.

Conventions: `a334745` is 0-based (`a334745 0 = a334745 1 = 1`), so 1-based odd position
`2n - 1` corresponds to `a334745 (2 * (n - 1))`. Note that the checkerboard parity
argument is invariant under reflecting the spiral (clockwise vs counterclockwise).
Not covered: the m-gon geometric expansion interpretation of A247976 (only Greubel's
row recurrence and the explicit binomial closed form are formalized), or the even-position
terms `a334745 (2 * n + 1)`.

Credit: @jatin6, @yhay81
-/

namespace OMA.S_oeis_a334745_c2

def wave : ℕ → ℤ → ℤ → ℕ
  | 0, u, v => if u = 0 ∧ v = 0 then 1 else 0
  | r + 1, u, v =>
    if u.natAbs + v.natAbs = r + 1 then
      wave r (u - 1) v + wave r (u + 1) v + wave r u (v - 1) + wave r u (v + 1)
    else 0

def edge (r : ℕ) (q : ℤ → ℤ → ℕ) : List ℕ :=
  (List.range r).map fun j => q (j + 1 : ℕ) (r - (j + 1) : ℕ)

def spiral : ℕ → List ℕ
  | 0 => [1]
  | r + 1 =>
    let f := wave (r + 1)
    spiral r ++ edge (r + 1) f ++ edge (r + 1) (fun u v => f v (-u)) ++
      edge (r + 1) (fun u v => f (-u) (-v)) ++ edge (r + 1) (fun u v => f (-v) u)

def table : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j =>
    let m := n + 1
    if j = 0 then 1
    else if j + 1 = m then (m + 1) / 2
    else if m % 2 = 1 then
      if j ≤ m / 2 then table n j else table n (j - 1) + table n j
    else
      let k := if j < m / 2 then j else j - m / 2
      if k = 0 then 1 else table n (k - 1) + table n k

def rows : ℕ → List ℕ
  | 0 => []
  | n + 1 => rows n ++ (List.range (n + 1)).map (table (n + 1))

/-- Unit step on the counterclockwise integer square spiral starting at `(0, 0) → (1, 0)`. -/
def spiralStep (p : ℤ × ℤ) : ℤ × ℤ :=
  let x := p.1
  let y := p.2
  if x = 0 ∧ y = 0 then (1, 0)
  else if y < 0 ∧ y ≤ x ∧ x ≤ -y then (x + 1, y)
  else if 0 < x ∧ -x < y ∧ y < x then (x, y + 1)
  else if 0 < y ∧ -y < x ∧ x ≤ y then (x - 1, y)
  else (x, y - 1)

/-- Position of the `n`-th (0-based) entry on the counterclockwise square spiral. -/
def spiralPos : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 => spiralStep (spiralPos n)

/-- Diagonal adjacency on `ℤ²`. -/
def diagAdj (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs = 1 ∧ (p.2 - q.2).natAbs = 1

instance (p q : ℤ × ℤ) : Decidable (diagAdj p q) := by
  unfold diagAdj; infer_instance

/-- OEIS A334745 (0-based): `a(0) = a(1) = 1`, and each subsequent entry is the sum of
all earlier diagonally adjacent entries on the square spiral. -/
def a334745 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    ∑ j : Fin (n + 2), if diagAdj (spiralPos j.val) (spiralPos (n + 2)) then a334745 j.val else 0

theorem main :
    (∀ r : ℕ, (spiral r).IsPrefix (rows (2 * r + 1))) ∧
    (∀ r : ℕ, (List.range (1 + 2 * r * (r + 1))).map (fun n => a334745 (2 * n)) = spiral r) ∧
    (∀ (n m : ℕ) (h : n < (rows m).length), a334745 (2 * n) = (rows m)[n]) ∧
    (∀ (r : ℕ) (u v : ℤ),
      wave r u v = if u.natAbs + v.natAbs = r then r.choose u.natAbs else 0) ∧
    (∀ (r j : ℕ), 1 ≤ r → j < 2 * r → table (2 * r) j = r.choose (j % r)) ∧
    (∀ (r j : ℕ), j < 2 * r + 1 →
      table (2 * r + 1) j = if j < r then r.choose j else (r + 1).choose (j - r)) ∧
    (∀ r : ℕ,
      rows (2 * r + 1) = spiral r ++ (List.range r).map (fun j => (r + 1).choose (j + 1))) := by
  sorry

end OMA.S_oeis_a334745_c2
