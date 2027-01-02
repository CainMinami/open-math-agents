-- corrects: oeis-a083338
import Mathlib

/-!
https://oeis.org/A083338 的注释须排除下标 1、2、3、5。
按非降序计数无序素数分拆，允许重复。以下等价式明确给出所有例外下标。
-/
namespace OMA.S_oeis_a083338_c2

def a (n : ℕ) : ℕ :=
  let s := Finset.range (n + 1)
  if Even n then
    ((s ×ˢ s).filter fun (p, q) =>
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n).card
  else
    ((s ×ˢ s ×ˢ s).filter fun (p, q, r) =>
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → (0 < a n ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5)) ↔
    (∀ n : ℕ, Even n → 4 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    (∀ n : ℕ, Odd n → 7 ≤ n → ∃ p q r : ℕ,
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n) := by sorry

end OMA.S_oeis_a083338_c2
