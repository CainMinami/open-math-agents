-- corrects: oeis-a293181
import Mathlib

/-!
# A293181: invariant k-partitions of {1..2n} and Kurkov's formula (completing edition)

Source: https://oeis.org/A293181 (OEIS Foundation, CC BY-SA 4.0)
Related entries: https://oeis.org/A000085 and https://oeis.org/A038205
Credit: @pankajarm

Entry name (Andrew Howroyd): "Irregular triangle read by rows: T(n,k) is the number of k-partitions
of {1..2n} that are invariant under a permutation consisting of n 2-cycles (1 <= k <= 2n)."
Formula section: Russell's recurrence T(m,k) = [m>0] (k T(m-1,k) + T(m-1,k-1) + T(m-1,k-2)) +
[m=0][k=0], and Kurkov's conjecture T(n,k) = R(n,k) - R(n,k-1) with
R(n,k) = Sum_{m=0..k} m^n A000085(m) A038205(k-m) / (m! (k-m)!).

Parent: `oeis-a293181` on main, statement by @marcusbuffett. It defines T(n,k) by Russell's
recurrence only and does not define the partitions of the entry's name. This edition adds them.

This edition. The permutation is fixed as sw = (1 2)(3 4) ... (2n-1 2n); all fixed-point-free
involutions of {1..2n} are conjugate, so the count does not depend on the choice. A partition is a
finite set of blocks (finite sets of numbers); it is invariant when sw maps every block onto a block.
`count n k` is the number of invariant partitions of {1, ..., 2n} into k blocks. `main` states
1. the parent's theorem (Kurkov's formula for Russell's T, all n, k >= 0), kept word for word;
2. `count n k = T n k` for all n, k >= 0. This covers the triangle (n >= 1, 1 <= k <= 2n) and the
   conventions count 0 0 = 1 (the empty partition of the empty set), count n 0 = 0 for n > 0 and
   count n k = 0 for k > 2n, which are Russell's values of T.

Scope: the whole site question for the count of the entry's name.

Earlier work: the parent (above); the recurrence is Robert A. Russell's and the conjecture Mikhail
Kurkov's; the entry is Andrew Howroyd's.
-/

namespace OMA.S_oeis_a293181_c2

/-- The triangle T(n,k), by Russell's recurrence. -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 0
  | n + 1, 1 => T n 1 + T n 0
  | n + 1, k + 2 => (k + 2) * T n (k + 2) + T n (k + 1) + T n k

/-- A000085: number of involutions of [n]. -/
def a85 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => a85 (n + 1) + (n + 1) * a85 n

/-- A038205: number of permutations of [n] with all cycles of length at least 3. -/
def a38205 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => (n + 2) * a38205 (n + 2) + (n + 2) * (n + 1) * a38205 n

/-- Kurkov's R(n,k). -/
def R (n k : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (k + 1), (m : ℚ) ^ n * (a85 m : ℚ) * (a38205 (k - m) : ℚ) /
    ((m.factorial : ℚ) * ((k - m).factorial : ℚ))

/-- The fixed involution (1 2)(3 4) ... (2n-1 2n) of {1, ..., 2n}: odd x goes to x + 1, even x to
x - 1. -/
def sw (x : ℕ) : ℕ := if x % 2 = 1 then x + 1 else x - 1

/-- The k-partitions of {1..2n} invariant under `sw`: sets of k nonempty, pairwise disjoint blocks
covering {1, ..., 2n}, such that `sw` maps every block onto a block. -/
def InvPart (n k : ℕ) : Set (Finset (Finset ℕ)) :=
  {P | (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ B ∈ P, B ⊆ Finset.Icc 1 (2 * n)) ∧ (∀ x ∈ Finset.Icc 1 (2 * n), ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B.image sw ∈ P) ∧ P.card = k}

/-- A293181 as named: the number of these partitions. -/
noncomputable def count (n k : ℕ) : ℕ := (InvPart n k).ncard

theorem main :
    (∀ n k : ℕ, (T n k : ℚ) = R n k - (if k = 0 then 0 else R n (k - 1))) ∧
    ∀ n k : ℕ, count n k = T n k := by
  sorry

end OMA.S_oeis_a293181_c2
