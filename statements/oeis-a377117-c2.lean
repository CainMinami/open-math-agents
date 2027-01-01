-- corrects: oeis-a377117
import Mathlib

/-!
OEIS A377117, Clark Kimberling, https://oeis.org/A377117 (CC BY-SA 4.0).
For t³ = 2, b = t + t² satisfies b³ = 6(b + 1). The state starts with
the constant coefficients of b, b² and b³. We retain the displayed 1 at
index 1 only in the output. We strengthen eventual gap periodicity to pure
periodicity for every prime and omit the misindexed numerical examples.
-/
namespace OMA.S_oeis_a377117_c2

def step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2, 6 * (s.1 + s.2.1))

def state : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 4, 6)
  | n + 1 => step (state n)

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (state (n + 1)).1

noncomputable def gap (p i : ℕ) : ℕ :=
  Nat.nth (fun n => p ∣ a n) (i + 1) - Nat.nth (fun n => p ∣ a n) i

theorem main : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
    ∃ L : ℕ, 0 < L ∧ ∀ i : ℕ, gap p (i + L) = gap p i := by sorry

end OMA.S_oeis_a377117_c2
