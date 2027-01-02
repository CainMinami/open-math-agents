import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1

-- Reduction TwinPrimes.twin_primes.R3.H2.R3.H3.R1.H2.R1 of step TwinPrimes.twin_primes.R3.H2.R3.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1_H2_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical
open OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (u : ℝ), u < 0 → 0 < u → ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let R := B.filter fun p => 7 ≤ (p+2).primeFactorsList.length ∧
      Odd (p+2).primeFactorsList.length
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ R, G p) ≤ 0.07836 * (x*Real.log x)

/-- Second half. -/
def H2 : Prop :=
  ∀ (u : ℝ), ¬ (u < 0) → 0 < u → ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let R := B.filter fun p => 7 ≤ (p+2).primeFactorsList.length ∧
      Odd (p+2).primeFactorsList.length
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ R, G p) ≤ 0.07836 * (x*Real.log x)

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u
  by_cases hc : u < 0
  · exact @h1 u hc
  · exact @h2 u hc

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1_H2_R1
