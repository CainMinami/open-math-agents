-- corrects: oeis-a069208
import Mathlib

/-!
# A069208 and sums over powerful divisors

Sources: https://oeis.org/A069208 and https://oeis.org/A112526
(OEIS Foundation, CC BY-SA 4.0). Werner Schulte, 23 January 2025.

The first two assertions give Schulte's multiplicativity and inverse Möbius
transform claims. We express the latter by applying the Möbius transform
to the filtered sum. The last assertion is Schulte's companion formula
from the same date, with A069208 defined independently by totient ratios.
Only positive inputs matter for the sequence f.
-/

namespace OMA.S_oeis_a069208_c2

abbrev Powerful (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ^ 2 ∣ d

/-- A112526, extended by zero at zero. -/
def chi : ArithmeticFunction ℕ :=
  ⟨fun d => if Powerful d then 1 else 0, by simp [Powerful]⟩

def P (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors.filter Powerful, f d

/-- A069208. For d dividing n, φ(d) divides φ(n). -/
def A (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, n.totient / d.totient

theorem main :
    (∀ f : ℕ → ℤ, f 1 = 1 →
      (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) →
      (P f 1 = 1 ∧
        ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → P f (m * n) = P f m * P f n)) ∧
    (∀ (f : ℕ → ℤ) (n : ℕ), 0 < n →
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * P f (n / d) = (chi n : ℤ) * f n) ∧
    (∀ n : ℕ, 0 < n → A n = ∑ d ∈ n.divisors.filter Powerful, n / d) := by
  sorry

end OMA.S_oeis_a069208_c2
