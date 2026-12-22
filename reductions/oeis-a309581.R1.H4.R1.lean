import OMAReductions.R_oeis_a309581_R1

namespace OMA.R_oeis_a309581_R1_H4_R1

open OMA.S_oeis_a309581 Filter

/-- Product bridge `1 / 6 = (2 / 3) * (1 / 4)` from the density `1 / 4` of primes `p ≡ 1 (mod 8)`
and the relative density `2 / 3` of `zeros p = 2` within `p ≡ 1 (mod 8)`. -/
def H1 : Prop :=
  (Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : ℝ) / (primeCount x : ℝ))
    atTop (nhds (1 / 4)) ∧
   Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} : ℝ) /
        (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : ℝ))
    atTop (nhds (2 / 3))) →
  Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} : ℝ) / (primeCount x : ℝ))
    atTop (nhds (1 / 6))

/-- Residue-class prime density `1 / 4` for `1 (mod 8)` and relative two-zero density `2 / 3`. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : ℝ) / (primeCount x : ℝ))
    atTop (nhds (1 / 4)) ∧
  Tendsto (fun x : ℕ =>
      (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1 ∧ zeros p = 2} : ℝ) /
        (Set.ncard {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 8 = 1} : ℝ))
    atTop (nhds (2 / 3))

theorem main : H1 → H2 → OMA.R_oeis_a309581_R1.H4 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a309581_R1_H4_R1
