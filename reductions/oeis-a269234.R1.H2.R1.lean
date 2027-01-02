import OMAReductions.R_oeis_a269234_R1

namespace OMA.R_oeis_a269234_R1_H2_R1

open OMA.S_oeis_a269234 Filter

/-- Square-grid Tauberian bridge: density `1` of the integer gap inequality along square cutoffs
`N = m^2` implies `AlmostAlways` along all positive integers `N`. -/
def H1 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ a n < 4 * Nat.log 3 (e n) ^ 2} : ℝ) /
        ((m ^ 2 : ℕ) : ℝ))
    atTop (nhds 1) →
  AlmostAlways (fun n => a n < 4 * Nat.log 3 (e n) ^ 2)

/-- Square-cutoff core: density `1` of `a n < 4 * (Nat.log 3 (e n))^2` along `N = m^2`. -/
def H2 : Prop :=
  Tendsto
    (fun m : ℕ =>
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ^ 2 ∧ a n < 4 * Nat.log 3 (e n) ^ 2} : ℝ) /
        ((m ^ 2 : ℕ) : ℝ))
    atTop (nhds 1)

theorem main : H1 → H2 → OMA.R_oeis_a269234_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a269234_R1_H2_R1
