import OMAReductions.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (20600, 41200] at n = 30900.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset
open Polynomial Finset
open QuadraticAlgebra
open Polynomial
open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift
open OMA.S_oeis_a002893
open Polynomial
open Finset Polynomial
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 20600 < n → n ≤ 30900 → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    (∀ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∀ r : ℕ, n ≠ 3 * p ^ (r + 1)) →
    Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 30900 < n → n ≤ 41200 → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    (∀ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∀ r : ℕ, n ≠ 3 * p ^ (r + 1)) →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 30900
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
