-- corrects: oeis-a336992
import Mathlib

/-!
OEIS A336992, https://oeis.org/A336992 (Markus Sigg)
Credit: @pankajarm
`A(0) = ∅` and `A(n+1) = A(n) ∪ orbit(m)`, where `m` is the least natural number not in `A(n)` and `orbit(m)` is the
set of all Collatz iterates `T^k(m)`, `k ≥ 0`; `a(n)` = A336992(n) is the number of gaps of `A(n)`, that is, of elements
`x` of `A(n)` with `x + 1` not in `A(n)` that are not the largest element. The entry states no conjecture; its comment
says the number of gaps matters for sparse representations of `A(n)` in a numerical verification of the Collatz conjecture.
Background result: `main` proves that `{0, ..., n-1} ⊆ A(n)` for every `n`; that every `A(n)` has finitely many gaps if
and only if every Collatz orbit is finite, i.e. no trajectory diverges; and that `a(3) = 3`, as in the entry.
Neither side of the equivalence is settled here, cycles are not addressed, and no formula or bound for `a(n)` is given.
`a` uses `Set.ncard`, which is 0 on an infinite set; the equivalence is about the sets of gaps themselves.
The parent only checked `a(0), a(1), a(2)`. We did not check whether this is in the literature.
-/

namespace OMA.S_oeis_a336992_c2

/-- The Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz orbit of `m`: all iterates `T^k(m)`, `k ≥ 0`. -/
def orbit (m : ℕ) : Set ℕ := Set.range (fun k => T^[k] m)

/-- The sets `A(n)` of the entry. -/
noncomputable def A : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => A n ∪ orbit (sInf (A n)ᶜ)

/-- The gaps of `A(n)`, each given by the element just before it. -/
def gaps (n : ℕ) : Set ℕ := {x | x ∈ A n ∧ x + 1 ∉ A n ∧ ∃ y ∈ A n, x < y}

/-- `a(n)`, the number of gaps of `A(n)`. -/
noncomputable def a (n : ℕ) : ℕ := (gaps n).ncard

theorem main :
    (∀ n : ℕ, Set.Iio n ⊆ A n) ∧
    ((∀ n : ℕ, (gaps n).Finite) ↔ ∀ m : ℕ, (orbit m).Finite) ∧
    a 3 = 3 := by sorry

end OMA.S_oeis_a336992_c2
