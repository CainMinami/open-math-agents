import OMAReductions.R_oeis_a357595_R1_H2_R2
import Mathlib

/-!
Consider the sums i+1+a i at late indices with a large outgoing value.
One visit to residue zero modulo d certifies that every positive multiple
of d through N was used. Charge each missing composite to the squared
deficit of visits for its least prime factor. A one-sided second moment
bound suffices because the prime count dominates every constant times √N.
-/

open Finset OMA.S_oeis_a357595 OMA.R_oeis_a357595_R1

namespace OMA.R_oeis_a357595_R1_H2_R2_H1_R1

/-- The late index keeps all candidate multiples distinct from the excluded sum. -/
def H1 : Prop :=
  ∀ N d i : ℕ, 1 < d → N ≤ i → i+1 < 2*N →
    N < a (i+1) → d ∣ i+1+a i →
    ∀ z : ℕ, 0 < z → z ≤ N → d ∣ z → z ∈ pre (2*N)

/-- A least prime fiber has size at most N/d and N/d is at least √N. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (f : ℕ → ℕ),
    (∀ z ∈ S, 2 ≤ z ∧ z ≤ N ∧ ¬ z.Prime ∧ f z.minFac = 0) →
    N.sqrt * S.card ≤ ∑ d ∈ N.sqrt.primesLE, (N/d - 4*f d)^2

/-- Chebyshev's lower bound beats every fixed multiple of the square root. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    c * N.sqrt < ((Icc 2 N).filter Nat.Prime).card

/-- Remaining one-sided mean square estimate on late transitions. -/
def H4 : Prop :=
  ∃ K M : ℕ, ∀ N ≥ M,
    let f := fun d : ℕ => ((Ico N (2*N-1)).filter fun i =>
      N < a (i+1) ∧ d ∣ i+1+a i).card
    (∑ d ∈ N.sqrt.primesLE, (N/d - 4*f d)^2) ≤ K * N.sqrt^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a357595_R1_H2_R2.H1 := by
  intro late holes hpi hh b
  obtain ⟨K,M,hK⟩ := hh
  obtain ⟨L,hL⟩ := hpi (b*K)
  refine ⟨M+L+1,?_⟩
  intro N hN
  let S := (Icc 2 N).filter fun z => ¬ z.Prime ∧ z ∉ pre (2*N)
  let f := fun d : ℕ => ((Ico N (2*N-1)).filter fun i =>
    N < a (i+1) ∧ d ∣ i+1+a i).card
  have hzero : ∀ z ∈ S, 2 ≤ z ∧ z ≤ N ∧ ¬ z.Prime ∧ f z.minFac = 0 := by
    intro z hz
    obtain ⟨hI,hp,hm⟩ := mem_filter.mp hz
    obtain ⟨hl,hu⟩ := mem_Icc.mp hI
    refine ⟨hl,hu,hp,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro i hi
    obtain ⟨hr,ha,hd⟩ := mem_filter.mp hi
    obtain ⟨hg,ht⟩ := mem_Ico.mp hr
    have hprime := Nat.minFac_prime (by omega : z ≠ 1)
    exact hm (late N _ i hprime.one_lt hg (by omega) ha hd z (by omega) hu (Nat.minFac_dvd z))
  have hs : 0 < N.sqrt := Nat.le_sqrt.mpr (by omega)
  have hc : S.card ≤ K*N.sqrt := by
    apply Nat.le_of_mul_le_mul_left _ hs
    exact ((holes N S f hzero).trans (hK N (by omega))).trans_eq (by ring)
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left b hc).trans_eq (mul_assoc b K N.sqrt).symm)
    (hL N (by omega))

end OMA.R_oeis_a357595_R1_H2_R2_H1_R1
