-- corrects: oeis-a290251
import Mathlib

/-!
# A290251: number of parts of the partition with viabin number n, on the partitions

Source: https://oeis.org/A290251 and https://oeis.org/A063787
Credit: completing edition by @pankajarm (former edition by @marcusbuffett).

**The entry.** A290251 (Emeric Deutsch, offset 0): a(n) is the number of parts in the integer
partition having viabin number n. The viabin number of an integer partition: consider the southeast
border of its Ferrers board and the binary number obtained by replacing each east step with 1 and
each north step, except the last one, with 0. Data 0, 1, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, ... Formula
section: a(n) = 1 + number of 0's in the binary form of n, for n > 0. Omar E. Pol's three
conjectures on the triangle T(n,k) (rows of lengths A011782) are the site question.

**The former edition** (statement and proof by @marcusbuffett) defines a(n) by the formula (a(0) = 0,
and 1 + the number of 0's in the binary expansion of n for n > 0) and proves Pol's three conjectures
for it. It does not define partitions or viabin numbers.

**What is stated here.** A partition is Mathlib's `Nat.Partition m`, for any size m. Its parts,
sorted increasingly, are the row lengths of its Ferrers board from the bottom row up (the board is
left justified, the largest row on top). The southeast border, from the lower left end to the upper
right end, is: east steps along the bottom row (the smallest part x), then for each next part y a north
step followed by y - x east steps, and finally a last north step, which is left out. `word` writes
east as `true` (digit 1) and north as `false` (digit 0), the last north step omitted; `viabin μ` reads
this word as a binary number, most significant digit first (`Nat.ofDigits 2` of the reversed digits).
The empty partition has the empty word and viabin number 0. `main` says: (1) the number of parts of
every partition is a of its viabin number; (2) every n is the viabin number of some partition; (3) two
partitions with the same viabin number are equal (same size, same parts), so a(n) is the number of
parts of the partition having viabin number n, as the entry says; (4) Pol's three conjectures, the
former edition's theorem word for word.
-/

namespace OMA.S_oeis_a290251_c2

/-- A290251(n). -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else 1 + (Nat.digits 2 n).count 0

/-- A011782: the length of row n of the triangle. -/
def rowLen (n : ℕ) : ℕ := if n = 0 then 1 else 2 ^ (n - 1)

/-- The index in A290251 of the first entry of row n. -/
def rowStart (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (n - 1)

/-- T(n,k), meaningful for 1 <= k <= rowLen n. -/
def T (n k : ℕ) : ℕ := a (rowStart n + k - 1)

/-- The row in which column k begins. -/
noncomputable def firstRow (k : ℕ) : ℕ := sInf {n : ℕ | k ≤ rowLen n}

/-- A063787(m) for m >= 1. -/
def b (m : ℕ) : ℕ := (Nat.digits 2 (m - 1)).count 1 + 1

/-- The border after a part `p`: for each further part `x`, a north step and `x - p` east steps. -/
def rest (p : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: xs => false :: (List.replicate (x - p) true ++ rest x xs)

/-- The southeast border word of the Ferrers board whose rows, from the bottom, are the entries of
the increasing list `l` (east = `true`, north = `false`, the last north step left out). -/
def word : List ℕ → List Bool
  | [] => []
  | x :: xs => List.replicate x true ++ rest x xs

/-- The viabin number of a partition. -/
def viabin {m : ℕ} (μ : Nat.Partition m) : ℕ :=
  Nat.ofDigits 2 ((word (μ.parts.sort (· ≤ ·))).reverse.map Bool.toNat)

theorem main :
    (∀ (m : ℕ) (μ : Nat.Partition m), a (viabin μ) = Multiset.card μ.parts) ∧
    (∀ n : ℕ, ∃ (m : ℕ) (μ : Nat.Partition m), viabin μ = n) ∧
    (∀ (m m' : ℕ) (μ : Nat.Partition m) (μ' : Nat.Partition m'), viabin μ = viabin μ' →
      m = m' ∧ μ.parts = μ'.parts) ∧
    (∀ k : ℕ, 1 < k → (∃ j : ℕ, k = 2 ^ j) →
      ∀ m : ℕ, T (firstRow k + m) k = m + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, T (firstRow k + m) k = T (firstRow k) k + m) ∧
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (n - 1) → T n k = b (2 ^ (n - 1) - k + 1)) := by
  sorry

end OMA.S_oeis_a290251_c2
