import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2

-- Reduction TwinPrimes.twin_primes.R3.H2.R3.H4.R2.H3.R1 of step TwinPrimes.twin_primes.R3.H2.R3.H4.R2.H3
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2_H3_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical
open OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (u : ℝ), u ≤ 1 ∧ 0 < u ∧ ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let Q := fun (m : ℕ) (t : ℝ) =>
      ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - Real.log d) 0)^2
    let R := 0.2499 * L
    let D := (Ioc x (2*x)).filter fun n =>
      n+2 ≤ 2*x ∧ Odd n ∧ Squarefree n ∧ n.primeFactorsList.length ∈ Set.Icc 2 4 ∧
      Squarefree (n+2) ∧
      (∀ q : ℕ, q ∈ (n+2).primeFactors → u^2 * L < Real.log q) ∧
      (n+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun n : ℕ => Real.log n * Q (n+2) (Real.log (n+2:ℕ)/2)
    let A := ∑ n ∈ D, (Q n R / R^2)^2 * G n
    4.278 * (x*L) ≤ A

/-- Second half. -/
def H2 : Prop :=
  ∃ (u : ℝ), ¬ u ≤ 1 ∧ 0 < u ∧ ∀ᶠ x : ℕ in atTop,
    let L := Real.log x
    let Q := fun (m : ℕ) (t : ℝ) =>
      ∑ d ∈ m.divisors, (μ d:ℝ) * (max (t - Real.log d) 0)^2
    let R := 0.2499 * L
    let D := (Ioc x (2*x)).filter fun n =>
      n+2 ≤ 2*x ∧ Odd n ∧ Squarefree n ∧ n.primeFactorsList.length ∈ Set.Icc 2 4 ∧
      Squarefree (n+2) ∧
      (∀ q : ℕ, q ∈ (n+2).primeFactors → u^2 * L < Real.log q) ∧
      (n+2).primeFactorsList.length ∈ Set.Icc 2 3
    let G := fun n : ℕ => Real.log n * Q (n+2) (Real.log (n+2:ℕ)/2)
    let A := ∑ n ∈ D, (Q n R / R^2)^2 * G n
    4.278 * (x*L) ≤ A

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨u, _hc, hrest⟩
  exact ⟨u, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H4_R2_H3_R1
