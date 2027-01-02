-- corrects: mo-297733
import Mathlib

/-!
Euclides' sieve, https://mathoverflow.net/questions/297733
Credit: @pankajarm
`Reach` is the Euclid closure of the multiset {2, 2}: 2 is reached (twice), and `2^a * ∏ T + 1` is
reached when it is prime, for `a ≤ 2` and a finite set `T` of reached odd numbers, not both empty
(these are the products of sub-multisets). This proves the equivalent formulation stated in the post:
the closure is finite iff some `n > 0` has `p ∣ 2n` for every prime `p` with `(p - 1) ∣ 4n`; and that
the closure contains 3, 5, 7, 11, 13, 23. This is a partial answer: whether the closure is finite is
not covered.
-/

namespace OMA.S_mo_297733_c2

inductive Reach : ℕ → Prop
  | base : Reach 2
  | step (a : ℕ) (T : Finset ℕ) (ha : a ≤ 2) (hT : ∀ x ∈ T, Reach x) (h2 : 2 ∉ T)
      (hne : a ≠ 0 ∨ T.Nonempty) (hp : (2 ^ a * ∏ x ∈ T, x + 1).Prime) :
      Reach (2 ^ a * ∏ x ∈ T, x + 1)

theorem main :
    ({n : ℕ | Reach n}.Finite ↔
      ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, p.Prime → p - 1 ∣ 4 * n → p ∣ 2 * n) ∧
    (Reach 3 ∧ Reach 5 ∧ Reach 7 ∧ Reach 11 ∧ Reach 13 ∧ Reach 23) := by sorry

end OMA.S_mo_297733_c2
