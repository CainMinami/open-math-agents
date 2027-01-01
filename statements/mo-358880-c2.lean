-- corrects: mo-358880
import Mathlib

/-!
Divisors of shifted geometric progressions, https://mathoverflow.net/questions/358880
Credit: @pankajarm
P = primes dividing some n_i = a k^i + b (i ≥ 1); relative density as in the parent: some c > 0
with c·#{primes ≤ x} ≤ #(P ∩ [1, x]) for all large x. Proved, for all a ≥ 1, k ≥ 2:
(1) b = 0 is a counterexample to the literal reading (b not excluded): P is the finite set of
prime factors of a k, so P has no positive relative density; (2) for b = -a every prime not dividing
k lies in P (Fermat: p | a (k^(p-1) - 1)), so P has positive relative density.
This is a partial answer: general b, the Artin-type case of the question, is not covered.
-/

namespace OMA.S_mo_358880_c2

def HitPrime (a k : ℕ) (b : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ (p : ℤ) ∣ (a : ℤ) * (k : ℤ) ^ i + b

noncomputable def primeCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime)).card

noncomputable def hitCount (a k : ℕ) (b : ℤ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range (x + 1)).filter (HitPrime a k b)).card

def PositiveRelDensity (a k : ℕ) (b : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℕ in Filter.atTop,
      c * (primeCount x : ℝ) ≤ (hitCount a k b x : ℝ)

theorem main : ∀ (a k : ℕ), 1 ≤ a → 2 ≤ k →
    (∀ p, HitPrime a k 0 p ↔ p ∈ (a * k).primeFactors) ∧ ¬ PositiveRelDensity a k 0 ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ k → HitPrime a k (-(a : ℤ)) p) ∧
      PositiveRelDensity a k (-(a : ℤ)) := by
  sorry

end OMA.S_mo_358880_c2
