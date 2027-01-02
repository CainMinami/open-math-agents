-- corrects: oeis-a251621
import Mathlib

/-!
OEIS A251621, https://oeis.org/A251621 (Reinhard Zumkeller)
Credit: @pankajarm
A098550 (Yellowstone permutation): `y(1), y(2), y(3) = 1, 2, 3`, and `y(n)` is the least number not used before that
shares a factor with `y(n-2)` and none with `y(n-1)`. A249943(n) is the least `k` with `1, ..., n` all among
`y(1), ..., y(k)`. A251621 lists the lengths of the maximal blocks of equal consecutive values of A249943.
Vladimir Shevelev conjectures that `a(n) = A001223(n-5) = prime(n-4) - prime(n-5)` for all `n ≥ 13`.
Partial answer: `main` checks the conjecture for `13 ≤ n ≤ 19` only; the general case stays open (Klee noted it is
equivalent to his conjectures in A251416). `bnd r` is the last index of the `r`-th block, so block `r + 1` ends at the
first `j > bnd r` with `A249943(j + 1) ≠ A249943(bnd r + 1)`; the parent's recurrence took the first index of the next
block instead and so had the wrong block lengths. These definitions reproduce the 34 listed terms we compared.
-/

namespace OMA.S_oeis_a251621_c2

/-- The term of A098550 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n) for `n ≥ 1`. -/
noncomputable def y (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A249943(n): the least `k` such that `1, ..., n` all occur among `y 1, ..., y k` (`0` if none). -/
noncomputable def S (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ y i = m}

/-- The last index of the `r`-th maximal block of equal values of A249943 (`bnd 0 = 0`). -/
noncomputable def bnd : ℕ → ℕ
  | 0 => 0
  | r + 1 => sInf {j : ℕ | bnd r < j ∧ S (j + 1) ≠ S (bnd r + 1)}

/-- A251621(n): the length of the `n`-th block. -/
noncomputable def a (n : ℕ) : ℕ := bnd n - bnd (n - 1)

theorem main : ∀ n : ℕ, 13 ≤ n → n ≤ 19 →
    a n = Nat.nth Nat.Prime (n - 5) - Nat.nth Nat.Prime (n - 6) := by sorry

end OMA.S_oeis_a251621_c2
