import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1
import Mathlib

/-!
A criterion for the branches of Kimberling's walk based on chains of blocked
jumps. Work in a height interval [L,U]. Mark the jumps longer than z for
which the endpoint and the origin translated by z lie in that interval.
If z is missing, each marked jump points to a strictly earlier landing in
the interval. The edges form disjoint chains because origins are distinct.
Their lengths are distinct positive integers. Thus their total is at least
triangular in the number of marks, but at most the sum of the distances
from unmarked landings to U. This removes the dependence on the two
reference indices from the large-jump problem.

The proof uses the greedy specification and injectivity of @perturbedmuffin
and the reference walk from @Zihanbubu.
-/
namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2

open OMA.S_oeis_a257902 Finset

/-- The chain bound for any seed, horizon and height interval. -/
def H1 : Prop :=
  ∀ d z L U : ℤ, ∀ N : ℕ, 0 < z → (∀ j ≤ N, y 0 d j ≠ z) →
    ∀ S : Finset ℕ, S = (range N).filter (fun i => L ≤ x 0 d (i+1) ∧ x 0 d (i+1) ≤ U) →
    ∀ A : Finset ℕ, A = S.filter (fun i => z < y 0 d (i+1) ∧ L ≤ x 0 d i + z) →
    (A.card : ℤ) * (A.card+1 : ℤ) ≤ 2 * ∑ j ∈ S \ A, (U - x 0 d (j+1))

/-- Short positive jumps, including all seeds that can interfere with them. -/
def H2 : Prop :=
  ∀ n j : ℕ, 0 < j → j < n → 0 < y 0 0 j → 0 < y 0 0 n → y 0 0 n ≤ 12 →
    ∃ k ≤ 2*n, y 0 (y 0 0 j) k = y 0 0 n

/-- Speed bound for the unperturbed walk alone. -/
def H3 : Prop :=
  ∀ n : ℕ, 13 ≤ y 0 0 n → 3*(y 0 0 n).toNat ≤ 2*n

/-- For each seed, find a strip crowded with larger jumps. Both the count
and the cost here are expressed without using any occurrence of jump z. -/
def H4 : Prop :=
  ∀ z d : ℤ, 13 ≤ z → 0 < d → d ≠ z →
    ∃ N : ℕ, N ≤ 3*z.toNat ∧ ∃ L U : ℤ,
      2*z ≤ L ∧ L ≤ 4*z ∧ U ≤ 5*z ∧
      let S := (range N).filter (fun i => L ≤ x 0 d (i+1) ∧ x 0 d (i+1) ≤ U)
      let A := S.filter (fun i => z < y 0 d (i+1) ∧ L ≤ x 0 d i + z)
      z ≤ 5*(A.card : ℤ) ∧
        2 * (∑ j ∈ S \ A, (U - x 0 d (j+1))) < (A.card : ℤ) * (A.card+1 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1.H3 := by
  intro chain short speed crowded n j hj hjn hd hz
  by_cases hs : y 0 0 n ≤ 12
  · exact short n j hj hjn hd hz hs
  have hbig : 13 ≤ y 0 0 n := by omega
  have hne : y 0 0 j ≠ y 0 0 n := fun he =>
    (ne_of_lt hjn) (OMA.R_oeis_a257902_R1.y_inj 0 0 he)
  obtain ⟨N,hN,L,U,_,_,_,_,ht⟩ := crowded _ _ hbig hd hne
  have hle := hN.trans (speed n hbig)
  by_contra! miss
  have hc := chain (y 0 0 j) (y 0 0 n) L U N hz
    (fun i hi => miss i (hi.trans hle)) _ rfl _ rfl
  exact (not_lt_of_ge hc) ht

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2

