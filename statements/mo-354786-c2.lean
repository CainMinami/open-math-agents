-- corrects: mo-354786
import Mathlib

/-!
https://mathoverflow.net/questions/354786 asks for a further use of
Fürstenberg's method. We give an affirmative answer by exhibiting a general
covering principle and its application to the prime divisors of n² + 1.
The indices of a closed cover of a cofinite proper subset must be infinite.
For the quadratic, the covering sets are the solutions of individual
divisibility conditions and the only uncovered integer is zero.
-/

namespace OMA.S_mo_354786_c2

def ProgressionOpen (U : Set ℤ) : Prop :=
  ∀ x ∈ U, ∃ d : ℤ, d ≠ 0 ∧ ∀ k : ℤ, x + d * k ∈ U

def QuadraticPrimes : Set ℕ :=
  {p | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ n ^ 2 + 1}

theorem main :
    ∃ t : TopologicalSpace ℤ,
      (∀ U : Set ℤ, t.IsOpen U ↔ ProgressionOpen U) ∧
      (∀ (I : Set ℕ) (F : ℕ → Set ℤ),
        (∀ i ∈ I, t.IsOpen (F i)ᶜ) →
        (⋃ i ∈ I, F i)ᶜ.Nonempty →
        (⋃ i ∈ I, F i)ᶜ.Finite → I.Infinite) ∧
      (∀ p ∈ QuadraticPrimes, t.IsOpen {n : ℤ | (p : ℤ) ∣ n ^ 2 + 1}ᶜ) ∧
      (⋃ p ∈ QuadraticPrimes, {n : ℤ | (p : ℤ) ∣ n ^ 2 + 1})ᶜ = {0} ∧
      QuadraticPrimes.Infinite := by sorry

end OMA.S_mo_354786_c2
