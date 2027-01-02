-- corrects: mo-455779
import Mathlib

/-!
The greedy set without Fibonacci differences, https://mathoverflow.net/questions/455779
Credit: @pankajarm
Partial answer. There is exactly one set `A` of naturals such that `n ∈ A` iff no smaller element of `A` differs from `n` by a
Fibonacci number; this is the greedy set of the question. For it we prove: no two elements differ by a Fibonacci number; at most
`2⌈N/10⌉` elements lie below `N` (so the upper density is at most 1/5, as in a comment of Roland Bacher); at least `N/(m-1)`
elements lie below `N` whenever `m ≥ 2` and `N ≤ fib m`, which is of order `N / log N`; and the first odd element is 169.
Whether `A` has a limit density, and the frequencies of gaps and of odd elements, are left open.
-/

namespace OMA.S_mo_455779_c2

/-- `d` is one of the Fibonacci numbers `1, 2, 3, 5, 8, ...`. -/
def IsFib (d : ℕ) : Prop := ∃ k, 2 ≤ k ∧ Nat.fib k = d

/-- `A` is produced by the greedy rule: running through `n = 0, 1, 2, ...`, the number `n` is put into `A`
exactly when it does not differ by a Fibonacci number from an element already chosen. -/
def IsGreedy (A : Set ℕ) : Prop :=
  ∀ n, n ∈ A ↔ ∀ a ∈ A, a < n → ¬ IsFib (n - a)

theorem main :
    (∃! A : Set ℕ, IsGreedy A) ∧
    ∀ A : Set ℕ, IsGreedy A →
      (∀ a ∈ A, ∀ b ∈ A, a < b → ¬ IsFib (b - a)) ∧
      (∀ N : ℕ, (A ∩ Set.Iio N).ncard ≤ 2 * ((N + 9) / 10)) ∧
      (∀ N m : ℕ, 2 ≤ m → N ≤ Nat.fib m → N ≤ (m - 1) * (A ∩ Set.Iio N).ncard) ∧
      (169 ∈ A ∧ ∀ a ∈ A, a < 169 → Even a) := by sorry

end OMA.S_mo_455779_c2
