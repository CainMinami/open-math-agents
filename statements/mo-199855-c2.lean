-- corrects: mo-199855
import Mathlib

/-!
MathOverflow 199855. Count unordered pairs of distinct parameters on the unit
circle, including tangencies. A point visited r times contributes choose(r,2).
Index i denotes frequency i - D.

The formula uses a hierarchy of real analytic functions of the coefficients.
Fix any dense sequence of configurations independently of the coefficients.
For each desired count n, the separation product excludes both the diagonal
and duplicate pairs in either orientation. The score is a finite exponential
sum with quadratic penalties in the real and imaginary coefficient coordinates.
The integer tests recover every threshold of the extended count, even for
retraced arcs. The tests involve unbounded indices, so the count itself is
not claimed to be analytic or the test to be a finite decision algorithm.
-/

namespace OMA.S_mo_199855_c2

noncomputable section

abbrev Coeff (D : ℕ) := Fin (2 * D + 1) → ℂ
abbrev Config (n : ℕ) := Fin n → Circle × Circle

def curve {D : ℕ} (p : Coeff D) (z : Circle) : ℂ :=
  (∑ i, p i * (z : ℂ) ^ i.val) / (z : ℂ) ^ D

def crossings {D : ℕ} (p : Coeff D) : Set (Set Circle) :=
  {s | ∃ z w : Circle, z ≠ w ∧ curve p z = curve p w ∧ s = {z, w}}

def separation {n : ℕ} (x : Config n) : ℝ :=
  (∏ i, dist (x i).1 (x i).2) *
  ∏ i, ∏ j, if i = j then 1 else
    dist (x i) (x j) * dist (x i) (x j).swap

def energy {D n : ℕ} (p : Coeff D) (x : Config n) : ℝ :=
  ∑ i, Complex.normSq (curve p (x i).1 - curve p (x i).2)

def score {D n : ℕ} (a : ℕ → Config n) (m k N t : ℕ) (p : Coeff D) : ℝ :=
  ∑ i ∈ Finset.range N, Real.exp ((t : ℝ) *
    ((m : ℝ) * separation (a i) - (k : ℝ) * energy p (a i) - 1))

theorem main : ∀ (D n : ℕ) (a : ℕ → Config n), DenseRange a →
    (∀ m k N t : ℕ, AnalyticOnNhd ℝ (score (D := D) a m k N t) Set.univ) ∧
    ∀ p : Coeff D, (n : ℕ∞) ≤ (crossings p).encard ↔
      ∃ m : ℕ, ∀ k : ℕ, ∃ N t : ℕ, (N : ℝ) < score a m k N t p := by sorry

end
end OMA.S_mo_199855_c2
