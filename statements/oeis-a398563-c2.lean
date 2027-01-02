-- corrects: oeis-a398563
import Mathlib

/-!
OEIS A398563 (https://oeis.org/A398563), Michael Shmoish.
先证明 Robert Israel 的两类表示刻画，再给出原条目的有限性推论。
用 r 表示孪生素数中较小的一个，较大者 p = r + 2。
-/
namespace OMA.S_oeis_a398563_c2

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → q < p →
      (Nat.IsSemiprime (p ^ 3 - q ^ 3) ↔
        ∃ r : ℕ, r.Prime ∧ p = r + 2 ∧
          ((q = 2 ∧ Nat.Prime (p ^ 2 + 2 * p + 4)) ∨
           (q = r ∧ Nat.Prime (3 * r ^ 2 + 6 * r + 4))))) ∧
    ({r : ℕ | r.Prime ∧ (r + 2).Prime}.Finite →
      {n : ℕ | Nat.IsSemiprime n ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ n = p ^ 3 - q ^ 3}.Finite) := by
  sorry

end OMA.S_oeis_a398563_c2
