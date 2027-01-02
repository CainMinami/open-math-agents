-- corrects: oeis-a257889
import Mathlib

namespace OMA.S_oeis_a257889_c2

/-- Coefficient of degree k in the square of the generating series. -/
def b (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), f j * f (k - j)

/-- Unfold the recurrence d times. The initial values are those in Hanna's
table. Both children have index at most ceil(i/2), so depth d covers i ≤ 2^d. -/
def stage : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, i => if i ≤ 1 then 1 else
      stage d (i / 2) * b (stage d) ((i + 1) / 2)

def a (i : ℕ) : ℕ := stage i i

theorem main :
    (∀ n : ℕ, 5 ∣ a (3 * 2 ^ n)) ∧
    (∀ n : ℕ, ¬ 5 ∣ a (3 * 2 ^ n - 1)) := by sorry

end OMA.S_oeis_a257889_c2
