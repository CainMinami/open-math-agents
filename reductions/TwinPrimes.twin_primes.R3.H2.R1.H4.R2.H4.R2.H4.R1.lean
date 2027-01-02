import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2

-- Reduction TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R2.H4.R1 of step TwinPrimes.twin_primes.R3.H2.R1.H4.R2.H4.R2.H4
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2_H4_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical
open OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (η : ℝ), η ≤ 1 ∧ 0 < η ∧ ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let W := fun m : ℕ =>
      (∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^(k+3)) / L^(k+3)
    let G := E.filter fun n => n.primeFactors.card ≤ k+3 ∧ (n+2).primeFactors.card ≤ k+3
    let S := (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ))
    (((k:ℝ)+3)^2-2*((k:ℝ)+3))*S + η ≤
      L^2 / (x:ℝ) * (∑ n ∈ G, |W n * W (n+2)|)

/-- Second half. -/
def H2 : Prop :=
  ∃ (η : ℝ), ¬ η ≤ 1 ∧ 0 < η ∧ ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let x := N^5
    let L := Real.log x
    let O := (Ioc x (2*x)).filter Odd
    let E := O.filter fun n => ¬ n.Prime ∧ ¬ (n+2).Prime
    let W := fun m : ℕ =>
      (∑ d ∈ m.divisors, (μ d:ℝ) * Real.log (m/d:ℕ)^(k+3)) / L^(k+3)
    let G := E.filter fun n => n.primeFactors.card ≤ k+3 ∧ (n+2).primeFactors.card ≤ k+3
    let S := (∑' n : ℕ, (∑ d ∈ n.divisors with Odd d, (μ d:ℝ)*d/d.totient) / (n:ℝ))
    (((k:ℝ)+3)^2-2*((k:ℝ)+3))*S + η ≤
      L^2 / (x:ℝ) * (∑ n ∈ G, |W n * W (n+2)|)

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨η, _hc, hrest⟩
  exact ⟨η, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R3_H2_R1_H4_R2_H4_R2_H4_R1
