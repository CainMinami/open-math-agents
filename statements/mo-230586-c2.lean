-- corrects: mo-230586
import Mathlib

/-!
MathOverflow 230586 asks about universality across combinatorial problems.
We test both extremes at speed n on the common scale k/n. Cut a word of length
n after k letters. Each right letter carries two bits. Each right letter also
allows m positions on the left to carry a bit, filling left positions in order
until the capacity or the left block is exhausted. Remaining positions are blank.
In the marked version one may additionally distinguish one left position.

Even with a common unique minimum and common endpoint values, no finite list of
profiles suffices. Yet distinct laws can share a profile. This concerns what
the stated generality forces, without a notion of a random combinatorial problem.
-/
namespace OMA.S_mo_230586_c2
open Filter Polynomial

def Objects (m : ℕ) (marked : Bool) (n k : ℕ) :=
  (Fin (n - k) → Fin 4) × (Fin (min k (m * (n - k))) → Fin 2) ×
    Fin (if marked then k + 1 else 1)

noncomputable def enumerator (m : ℕ) (marked : Bool) (n : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (Nat.card (Objects m marked n k))

noncomputable def law (m : ℕ) (marked : Bool) (n k : ℕ) : ℝ :=
  ((enumerator m marked n).coeff k : ℝ) /
    ∑ j ∈ Finset.range (n + 1), ((enumerator m marked n).coeff j : ℝ)

noncomputable def rate (m : ℕ) (x : ℝ) : ℝ :=
  (x + max 0 (x - m * (1 - x))) * Real.log 2

theorem main :
    (∀ m b n k, k ≤ n → 0 < (enumerator m b n).coeff k) ∧
    (∀ m b, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |-(Real.log (law m b n k)) / n - rate m (k / (n : ℝ))| < ε) ∧
    (∀ m n, 0 < n → law m false n 0 ≠ law m true n 0) ∧
    (∀ m l : ℕ, m < l → ∃ x ∈ Set.Ioo (0 : ℝ) 1, rate l x < rate m x) := by sorry

end OMA.S_mo_230586_c2
