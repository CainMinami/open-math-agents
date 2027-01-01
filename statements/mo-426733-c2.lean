-- corrects: mo-426733
import Mathlib

/-!
For each positive m, determine existence of a primitive progression by a
finite test on the divisors of m². Only the first two terms need be selected.
Source https://mathoverflow.net/questions/426733
-/

namespace OMA.S_mo_426733_c2

def IsPartner (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ IsSquare (m ^ 2 + n ^ 2)

def halfGaps (m : ℕ) : Finset ℕ :=
  (((m ^ 2).divisors.filter fun d =>
    d < m ^ 2 / d ∧ d % 2 = (m ^ 2 / d) % 2)).image fun d =>
      (m ^ 2 / d - d) / 2

theorem main : ∀ m : ℕ, 0 < m →
    ((∃ a b c : ℕ, IsPartner m a ∧ IsPartner m b ∧ IsPartner m c ∧
      a * c = b ^ 2 ∧ a < b ∧ b < c ∧
      Nat.gcd m (Nat.gcd a (Nat.gcd b c)) = 1) ↔
    (∃ a ∈ halfGaps m, ∃ b ∈ halfGaps m, a < b ∧ a ∣ b ^ 2 ∧
      b ^ 2 / a ∈ halfGaps m ∧
      Nat.gcd m (Nat.gcd a (Nat.gcd b (b ^ 2 / a))) = 1)) := by sorry

end OMA.S_mo_426733_c2
