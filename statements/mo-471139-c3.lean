-- corrects: mo-471139-c2
import Mathlib

/-!
# Shifted recursive formula for OEIS A329369

Source: https://mathoverflow.net/questions/471139

`a n` is OEIS A329369: with `m = Nat.size n + 1`, the number of permutations of `{1, ..., m}`
whose excedance set is `{m - i : 0 < i < m, bit (i - 1) of n is 1}`.

The original statement `mo-471139` omitted the binary-suffix bound `q < 2 ^ m` needed for
`2 ^ m * n + q` to prepend `n` above `q` without carry. The subsequent edition `mo-471139-c2`
only stated the base case `a (2 ^ k - 1) = 1` and omitted the recursive conjecture altogether.

This edition formalizes the full updated conjecture from the source:
- `leadOnes n` (`s(n)`, A090996), `remBits n` (`t(n)`, A087734), and `firstZeroRun n` (`r(n)`,
  A279209) decompose every `n` not of the form `2 ^ k - 1` as
  `n = t(n) + (2 ^ s(n) - 1) * 2 ^ (Nat.size (t(n)) + r(n))` with `s(n) > 0` and `r(n) > 0`.
- `W n k m` and `L n k m = (n - k)! * W (n - m) (k - m) (m + 1)` are the integer coefficients
  defined in the update.
- `recStep f n` is the conjectured recursive step at `n` applied to a sequence `f`.
- `main` proves:
  1. `a (2 ^ k - 1) = 1` for all `k` (so `m = 0, q = 0` yields the unshifted base values `1`).
  2. For all `m, q` with `q < 2 ^ m`, the shifted sequence `u ↦ a (2 ^ m * u + q)` satisfies
     the recursion `recStep` at every `n` not of the form `2 ^ k - 1`, and any sequence `b`
     agreeing with `u ↦ a (2 ^ m * u + q)` on all `2 ^ k - 1` and satisfying `b n = recStep b n`
     otherwise equals `u ↦ a (2 ^ m * u + q)` everywhere.
-/

namespace OMA.S_mo_471139_c3

/-- The permutations counted by A329369 at `n` (permutations of `Fin m`, shifted to `{1, ..., m}`). -/
def excPerms (n : ℕ) : Finset (Equiv.Perm (Fin (Nat.size n + 1))) :=
  Finset.univ.filter fun σ =>
    (Finset.univ.filter fun z : Fin (Nat.size n + 1) => z < σ z).image (fun z => z.val + 1) =
      ((Finset.Ico 1 (Nat.size n + 1)).filter fun i => n.testBit (i - 1)).image
        (fun i => Nat.size n + 1 - i)

/-- OEIS A329369. -/
def a (n : ℕ) : ℕ := (excPerms n).card

/-- Number of leading 1-bits in the binary expansion of `n` (OEIS A090996, `s(n)`). -/
def leadOnes (n : ℕ) : ℕ := n.size - (2 ^ n.size - 1 - n).size

/-- Remaining bits after removing the leading 1-run of `n` (OEIS A087734, `t(n)`). -/
def remBits (n : ℕ) : ℕ := n - (2 ^ leadOnes n - 1) * 2 ^ (n.size - leadOnes n)

/-- Length of the first run of 0-bits after the leading 1-run of `n` (OEIS A279209, `r(n)`). -/
def firstZeroRun (n : ℕ) : ℕ := n.size - leadOnes n - (remBits n).size

/-- The integer array `W(n, k, m)` from the updated question (`0` when `m = 0` or `k > n`). -/
def W : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | 0, 0, _ + 1 => 1
  | 0, _ + 1, _ + 1 => 0
  | n + 1, k, m + 1 =>
    if k ≤ n + 1 then
      (k + m + 1) * W n k (m + 1) +
        (match k with | 0 => 0 | k' + 1 => (n - k') * W n k' (m + 1)) +
        W (n + 1) k m
    else 0
termination_by n _ m => n + m

/-- The integer coefficients `L(n, k, m) = (n - k)! * W(n - m, k - m, m + 1)`. -/
def L (n k m : ℕ) : ℕ := (n - k).factorial * W (n - m) (k - m) (m + 1)

/-- One step of the conjectured recursion at `n` applied to a sequence `f`. -/
def recStep (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  let s := leadOnes n
  let t := remBits n
  let r := firstZeroRun n
  ∑ i ∈ Finset.range (s + 1),
    (∑ j ∈ Finset.range (s - i + 1),
      f (t + (2 ^ j - 1) * 2 ^ t.size) * (L s (s - i) j : ℚ)) / (i.factorial : ℚ) *
    ∑ j ∈ Finset.range (i + 1), ((s - j + 1 : ℕ) : ℚ) ^ r * (i.choose j : ℚ) * (-1 : ℚ) ^ j

theorem main :
    (∀ k : ℕ, a (2 ^ k - 1) = 1) ∧
    (∀ m q : ℕ, q < 2 ^ m →
      (∀ n : ℕ, (∀ k : ℕ, n ≠ 2 ^ k - 1) →
        (a (2 ^ m * n + q) : ℚ) = recStep (fun u => (a (2 ^ m * u + q) : ℚ)) n) ∧
      (∀ b : ℕ → ℚ,
        (∀ k : ℕ, b (2 ^ k - 1) = (a (2 ^ m * (2 ^ k - 1) + q) : ℚ)) →
        (∀ n : ℕ, (∀ k : ℕ, n ≠ 2 ^ k - 1) → b n = recStep b n) →
        ∀ n : ℕ, b n = (a (2 ^ m * n + q) : ℚ))) := by
  sorry

end OMA.S_mo_471139_c3
