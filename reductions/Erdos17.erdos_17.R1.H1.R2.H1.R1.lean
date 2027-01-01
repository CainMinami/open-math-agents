import OMAReductions.R_Erdos17_erdos_17_R1_H1_R2
import Mathlib

/-!
# A two-stage sieve for gaps divisible by six

Work with indices in a dyadic interval. The first sieve removes divisors
up to the cube root of the largest value. Charge any remaining composite
to a prime between that cutoff and the square root. Both counts are
normalized by the same local correction for primes dividing the shift.
The numerical threshold separates the two estimates on the dyadic scale.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R2_H1_R1

open Finset

open scoped Classical

private lemma charge {U k n a : ℕ} (ha : 1 < a) (hu : a ≤ U) (hc : ¬ a.Prime)
    (hsieve : ∀ p : ℕ, p.Prime → p^3 ≤ U → ¬ (p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1))
    (hd : ∀ p : ℕ, p ∣ a → (p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1)) :
    ∃ p ∈ (Icc 2 U.sqrt).filter (fun p => p.Prime ∧ U < p^3),
      p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1 := by
  have hp := Nat.minFac_prime (show a ≠ 1 by omega)
  have hhit := hd _ (Nat.minFac_dvd a)
  have hlarge : U < a.minFac^3 := lt_of_not_ge fun h => hsieve _ hp h hhit
  have hs : a.minFac ≤ U.sqrt := by
    rw [Nat.le_sqrt, ← pow_two]
    exact (Nat.minFac_sq_le_self (by omega) hc).trans hu
  exact ⟨_, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hs⟩, hp, hlarge⟩, hhit⟩

/-- Lower sieve estimate on arbitrarily large dyadic intervals. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ M : ℕ, ∃ m ≥ M,
  let U := 6 * (2 * 2^m + k) + 1
  let S := (Ioc (2^m) (2 * 2^m)).filter fun n : ℕ =>
    ∀ p : ℕ, p.Prime → p^3 ≤ U → ¬ (p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1)
  43 * 2^m * (∏ p ∈ k.primeFactors.filter (3 < ·), ((p : ℚ)-1) / (p-2 : ℚ)) < (m : ℚ)^2 * S.card

/-- Upper estimate for the sum of progression counts at intermediate primes. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ M : ℕ, ∀ m ≥ M,
  let U := 6 * (2 * 2^m + k) + 1
  let S := (Ioc (2^m) (2 * 2^m)).filter fun n : ℕ =>
    ∀ p : ℕ, p.Prime → p^3 ≤ U → ¬ (p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1)
  let P := (Icc 2 U.sqrt).filter fun p => p.Prime ∧ U < p^3
  let L := fun p : ℕ => S.filter fun n => p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1
  (m : ℚ)^2 * (∑ p ∈ P, (L p).card : ℕ) ≤ 43 * 2^m * (∏ p ∈ k.primeFactors.filter (3 < ·), ((p : ℚ)-1) / (p-2 : ℚ))

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H1_R2.H1 := by
  intro lower upper k
  by_cases hk : k = 0
  · subst k
    exact ⟨1, Or.inl (by norm_num)⟩
  obtain ⟨M, bound⟩ := upper k (by omega)
  obtain ⟨m, hm, many⟩ := lower k (by omega) M
  let U := 6 * (2 * 2^m + k) + 1
  let S := (Ioc (2^m) (2 * 2^m)).filter fun n : ℕ =>
    ∀ p : ℕ, p.Prime → p^3 ≤ U → ¬ (p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1)
  let P := (Icc 2 U.sqrt).filter fun p => p.Prime ∧ U < p^3
  let L := fun p : ℕ => S.filter fun n => p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1
  by_contra bad
  have sub : S ⊆ P.biUnion L := by
    intro n hn
    obtain ⟨hi, hv⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hi
    have hx : ∃ p ∈ P, p ∣ 6*n+1 ∨ p ∣ 6*(n+k)+1 := by
      by_cases h : (6*n+1).Prime
      · have hc : ¬ (6*(n+k)+1).Prime := fun hh => bad ⟨n, Or.inl ⟨h, hh⟩⟩
        exact charge (by omega) (by unfold U; omega) hc hv (fun _ hd => Or.inr hd)
      · exact charge (by omega) (by unfold U; omega) h hv (fun _ hd => Or.inl hd)
    obtain ⟨p, hp, hit⟩ := hx
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hn, hit⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le)
    (sq_nonneg (m : ℚ))).trans (bound m hm))) many

end OMA.R_Erdos17_erdos_17_R1_H1_R2_H1_R1
