-- corrects: oeis-a377117-c2
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic

/-!
OEIS A377117, https://oeis.org/A377117 (OEIS Foundation, CC BY-SA 4.0).

For `t = 2^(1/3)`, the polynomial `X^3 - 2` is irreducible over `Q`, so `{1, t, t^2}` is
linearly independent over `Q`. Hence for every `n : ℕ` there are unique integers
`r_n, s_n, t_n` with `(t + t^2)^n = r_n + s_n * t + t_n * t^2`. At `n = 0` the
coefficient vector is `(1, 0, 0)`. Multiplying `r + s * t + u * t^2` by `t + t^2` using
`t^3 = 2` yields `(2 * s + 2 * u) + (r + 2 * u) * t + (r + s) * t^2`. Iterating `step`
from `(1, 0, 0)` therefore produces `(r_n, s_n, t_n)` in `ℕ^3`, and `a n = (coords n).1`
is `r_n`, the term independent of `2^(1/3)` and `2^(2/3)` (`a 0 = 1`, `a 1 = 0`, `a 2 = 4`,
`a 3 = 6`, and `a (n + 3) = 6 * (a (n + 1) + a n)` for all `n`). Since `a 0 = 1` is
divisible by no prime `p`, the set `{n : ℕ | p ∣ a n}` is identical whether indices start
at `0` or at `1`.

How this edition corrects `oeis-a377117-c2`:
1. `oeis-a377117-c2` set `a 1 = 1` instead of the true constant coefficient `r_1 = 0`.
2. `oeis-a377117-c2` strengthened eventual periodicity of the gap sequence of `K(p)` to
   pure periodicity. On the true sequence `a n = r_n`, pure periodicity fails for `p = 3`:
   `a 0 = 1`, `a 1 = 0`, `a 2 = 4`, and `6 ∣ a n` for all `n ≥ 3`, so the indices divisible
   by `3` are `1, 3, 4, 5, ...` with gap sequence `2, 1, 1, 1, ...`, which is eventually
   periodic (from index `1`) but not purely periodic.
3. As in `oeis-a377117-c2`, the misindexed numerical period table in the OEIS comment is
   omitted, stating the general divisibility and eventual-periodicity conjecture for every
   prime `p`.
-/

namespace OMA.S_oeis_a377117_c3

/-- Multiplication by `t + t^2` in the basis `1, t, t^2` where `t^3 = 2`. -/
def step (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * v.2.1 + 2 * v.2.2, v.1 + 2 * v.2.2, v.1 + v.2.1)

/-- Coefficient vector `(r_n, s_n, t_n)` of `(2^(1/3) + 2^(2/3))^n` in the basis
`1, 2^(1/3), 2^(2/3)`. -/
def coords : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | n + 1 => step (coords n)

/-- The term `r_n` independent of `2^(1/3)` and `2^(2/3)` in `(2^(1/3) + 2^(2/3))^n`. -/
def a (n : ℕ) : ℕ := (coords n).1

/-- Successive differences of the increasing sequence of indices `n` with `p ∣ a n`. -/
noncomputable def gap (p i : ℕ) : ℕ :=
  Nat.nth (fun n => p ∣ a n) (i + 1) - Nat.nth (fun n => p ∣ a n) i

/-- For every prime `p`, infinitely many terms `a n` are divisible by `p`, and the
difference sequence of the indices `n` with `p ∣ a n` is eventually periodic. -/
theorem main : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
    ∃ K L : ℕ, 0 < L ∧ ∀ i ≥ K, gap p (i + L) = gap p i := by
  sorry

end OMA.S_oeis_a377117_c3
