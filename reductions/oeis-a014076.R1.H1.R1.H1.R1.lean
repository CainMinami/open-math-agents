import OMAReductions.R_oeis_a014076_R1_H1_R1
import Mathlib

/-! Sieve the shifted primes in order, separating the product of local densities
from the signed errors on the primes surviving earlier tests. -/

namespace OMA.R_oeis_a014076_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let P := (Ioc N (2*N)).filter Nat.Prime
    let S := (Icc 3 (2*N+2)).filter fun q => q.Prime ∧ q^4 ≤ 2*N+2
    (((Ioc N (2*N)).filter fun p => p.Prime ∧
      2*N+2 < (p+2).minFac^4).card : ℝ) =
      ∑ p ∈ P, ∏ q ∈ S, (1 - if q ∣ p+2 then (1:ℝ) else 0)

def H2 : Prop :=
  ∀ (P S : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
    (∑ p ∈ P, ∏ q ∈ S, f p q) = (P.card : ℝ) * (∏ q ∈ S, g q) +
      ∑ q ∈ S, (∑ p ∈ P, (∏ r ∈ S with r < q, f p r) * (f p q - g q)) *
        (∏ r ∈ S with q < r, g r)

/-- Main term using the local density of one excluded nonzero residue class. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    let P := (Ioc N (2*N)).filter Nat.Prime
    let S := (Icc 3 (2*N+2)).filter fun q => q.Prime ∧ q^4 ≤ 2*N+2
    (11/4 : ℝ) * N / (Real.log N)^2 <
      (P.card : ℝ) * ∏ q ∈ S, (1 - 1/((q:ℝ)-1))

/-- Lower control of the accumulated errors on an unbounded set of intervals. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    let P := (Ioc N (2*N)).filter Nat.Prime
    let S := (Icc 3 (2*N+2)).filter fun q => q.Prime ∧ q^4 ≤ 2*N+2
    let f := fun p q : ℕ => 1 - if q ∣ p+2 then (1:ℝ) else 0
    let g := fun q : ℕ => 1 - 1/((q:ℝ)-1)
    (-1/4 : ℝ) * N / (Real.log N)^2 ≤
      ∑ q ∈ S, (∑ p ∈ P, (∏ r ∈ S with r < q, f p r) * (f p q - g q)) *
        (∏ r ∈ S with q < r, g r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a014076_R1_H1_R1.H1 := by
  rintro hcount hsplit ⟨A, hmain⟩ herr B
  obtain ⟨N, hN, hlow⟩ := herr (A+B+2)
  have hhigh := hmain N (by omega)
  let P := (Ioc N (2*N)).filter Nat.Prime
  let S := (Icc 3 (2*N+2)).filter fun q => q.Prime ∧ q^4 ≤ 2*N+2
  let f := fun p q : ℕ => 1 - if q ∣ p+2 then (1:ℝ) else 0
  let g := fun q : ℕ => 1 - 1/((q:ℝ)-1)
  refine ⟨N, by omega, ?_⟩
  rw [hcount N (by omega)]
  change (5/2 : ℝ) * N / (Real.log N)^2 < ∑ p ∈ P, ∏ q ∈ S, f p q
  rw [hsplit P S f g]
  refine lt_of_eq_of_lt ?_ (add_lt_add_of_lt_of_le hhigh hlow)
  ring

end OMA.R_oeis_a014076_R1_H1_R1_H1_R1
