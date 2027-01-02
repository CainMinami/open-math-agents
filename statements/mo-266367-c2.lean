-- corrects: mo-266367
import Mathlib

/-!
Smallest set of couples in [n] stable by permutations, https://mathoverflow.net/questions/266367
Credit: @pankajarm
A set S of pairs of distinct elements of [n] is covering if every permutation p sends some pair of S to a pair of S.
This is a partial answer on the minimal size m(n). Proved: n (n - 1) <= |S|^2 for every covering S, hence |S| >= n when
n >= 2; for every n >= 4 there is a covering set with exactly 2n - 3 pairs, one fewer than the 2n - 2 pairs of the star
suggested by domotorp in the comments (arcs 0 -> i and i -> n-1 for the middle i, and 1 -> 0). So n <= m(n) <= 2n - 3 for n >= 4.
Also m(3) = 4, as the asker says, and m(4) = 5 (a comment there gives 4).
The exact value of m(n) for general n is not determined here. `Fin n` models [n].
-/

namespace OMA.S_mo_266367_c2

/-- `S` consists of pairs of distinct elements, and every permutation sends some pair of `S` into `S`. -/
def Covering {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ x ∈ S, x.1 ≠ x.2) ∧
  ∀ p : Equiv.Perm (Fin n), ∃ a ∈ S, ∃ b ∈ S, p a.1 = b.1 ∧ p a.2 = b.2

theorem main :
    (∀ n : ℕ, ∀ S : Finset (Fin n × Fin n), Covering S → n * (n - 1) ≤ S.card ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n × Fin n), Covering S → n ≤ S.card) ∧
    (∀ n : ℕ, 4 ≤ n → ∃ S : Finset (Fin n × Fin n), Covering S ∧ S.card = 2 * n - 3) ∧
    IsLeast {k | ∃ S : Finset (Fin 3 × Fin 3), Covering S ∧ S.card = k} 4 ∧
    IsLeast {k | ∃ S : Finset (Fin 4 × Fin 4), Covering S ∧ S.card = k} 5 := by sorry

end OMA.S_mo_266367_c2
