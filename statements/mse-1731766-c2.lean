-- corrects: mse-1731766
import Mathlib

/-!
The proposed argument at https://math.stackexchange.com/questions/1731766
tests runner j only at positive multiples of the common return period of
the other runners. On a unit circle this period is 1 / d, where d is the
gcd of their speeds. We characterize exactly when the strict test succeeds
and ask whether it succeeds universally, without assuming that arbitrary
lonely times have to be return times.
-/
namespace OMA.S_mse_1731766_c2

def otherGcd {k : ℕ} (m : Fin k → ℕ) (j : Fin k) : ℕ :=
  (Finset.univ.erase j).gcd m

noncomputable def gap {k : ℕ} (m : Fin k → ℕ) (j : Fin k) (n : ℕ) : ℝ :=
  let x := (m j : ℝ) * n / otherGcd m j
  |x - round x|

def admissible {k : ℕ} (m : Fin k → ℕ) : Prop :=
  Function.Injective m ∧ (∀ i, 0 < m i) ∧ Finset.univ.gcd m = 1

theorem main :
    (∀ (k : ℕ), 2 ≤ k → ∀ m : Fin k → ℕ, admissible m → ∀ j : Fin k,
      (∃ n : ℕ, 0 < n ∧ 1 / (k : ℝ) < gap m j n) ↔
        otherGcd m j < k * (otherGcd m j / 2)) ∧
    ¬ (∀ (k : ℕ), 2 ≤ k → ∀ m : Fin k → ℕ, admissible m → ∀ j : Fin k,
      ∃ n : ℕ, 0 < n ∧ 1 / (k : ℝ) < gap m j n) := by sorry

end OMA.S_mse_1731766_c2
