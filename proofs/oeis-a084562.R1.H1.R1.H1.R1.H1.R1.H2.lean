import OMAReductions.R_oeis_a084562_R1_H1_R1_H1_R1_H1_R1

-- Parts of this file are adapted from the merged proof of oeis-a084562.R1.H1.R1.H1.R1.H2
-- by @tharunekam: https://github.com/lefttosolve2/open-math-agents/pull/407773

/-!
For even `n` with `75 < n ≤ 150` the listed finset has no element above `68`, so `n` is not
in it.  Each of the 38 even `n` in this range has at least three partitions into two odd
primes `p ≤ n - p`; the witness triples below are checked with a bounded trial-division
primality test (`isPrimeB`, certified by `Nat.minFac`), so `numPartitions n ≥ 3` and both
sides of the equivalence fail.
-/

namespace Aux

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun q => q * q > n || n % q != 0)

private lemma isPrimeB_prime {n : ℕ} (hn : n ≤ 300) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hmin := Nat.minFac_prime (by omega : n ≠ 1)
  have hle : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_le : n.minFac ≤ 17 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := by
    have hcases : ∀ m : ℕ, m ≤ 17 → m.Prime → m ∈ smallPrimes := by
      intro m hm hmp
      interval_cases m <;>
        first
        | (simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; decide)
        | (exfalso; norm_num at hmp)
    exact hcases n.minFac hm_le hmin
  rcases hall n.minFac hmem with hgt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hdvd)

private def wit : List (ℕ × ℕ × ℕ) := [
  (3, 5, 17),
  (5, 7, 11),
  (7, 13, 19),
  (3, 11, 23),
  (5, 11, 13),
  (3, 7, 13),
  (5, 17, 29),
  (7, 11, 17),
  (3, 13, 19),
  (5, 11, 23),
  (7, 13, 17),
  (19, 31, 37),
  (3, 11, 17),
  (5, 13, 19),
  (3, 7, 31),
  (3, 5, 17),
  (5, 7, 11),
  (3, 7, 13),
  (3, 5, 11),
  (5, 7, 11),
  (3, 7, 13),
  (5, 11, 17),
  (7, 11, 13),
  (13, 19, 43),
  (11, 17, 23),
  (13, 17, 19),
  (19, 31, 61),
  (3, 17, 23),
  (5, 19, 23),
  (3, 7, 31),
  (5, 23, 29),
  (7, 11, 29),
  (3, 13, 31),
  (3, 5, 11),
  (5, 7, 13),
  (7, 19, 37),
  (11, 17, 41),
  (11, 13, 19)
]

private lemma chk_wit : ∀ k : ℕ, k < 38 →
    let n := 76 + 2 * k
    let t := wit[k]!
    let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2
    p1 < p2 ∧ p2 < p3 ∧ 2 * p3 ≤ n ∧
    p1 % 2 = 1 ∧ p2 % 2 = 1 ∧ p3 % 2 = 1 ∧
    isPrimeB p1 = true ∧ isPrimeB (n - p1) = true ∧
    isPrimeB p2 = true ∧ isPrimeB (n - p2) = true ∧
    isPrimeB p3 = true ∧ isPrimeB (n - p3) = true := by
  decide

theorem main_proof : OMA.R_oeis_a084562_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n h75 h150 hev _
  constructor
  swap
  · intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  intro hle
  obtain ⟨t, rfl⟩ := hev
  have hk : t - 38 < 38 := by omega
  have hc := chk_wit (t - 38) hk
  dsimp only at hc
  have hn_eq : 76 + 2 * (t - 38) = t + t := by omega
  rw [hn_eq] at hc
  obtain ⟨h12, h23, h3n, ho1, ho2, ho3, hp1, hq1, hp2, hq2, hp3, hq3⟩ := hc
  set p1 := (wit[t - 38]!).1
  set p2 := (wit[t - 38]!).2.1
  set p3 := (wit[t - 38]!).2.2
  let S := (Finset.range (t + t + 1)).filter
    (fun p => p.Prime ∧ Odd p ∧ (t + t - p).Prime ∧ Odd (t + t - p) ∧ p ≤ t + t - p)
  have hmem : ∀ p : ℕ, p % 2 = 1 → 2 * p ≤ t + t →
      isPrimeB p = true → isPrimeB (t + t - p) = true → p ∈ S := by
    intro p hop h2p hbp hbq
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      isPrimeB_prime (by omega) hbp,
      Nat.odd_iff.mpr hop,
      isPrimeB_prime (by omega) hbq,
      Nat.odd_iff.mpr (by omega),
      by omega⟩
  have hsub : ({p1, p2, p3} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem p1 ho1 (by omega) hp1 hq1
    · exact hmem p2 ho2 (by omega) hp2 hq2
    · exact hmem p3 ho3 h3n hp3 hq3
  have hcard : ({p1, p2, p3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  have hge3 : 3 ≤ OMA.S_oeis_a084562.numPartitions (t + t) := by
    change 3 ≤ S.card
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

end Aux

theorem OMA.solution : OMA.R_oeis_a084562_R1_H1_R1_H1_R1_H1_R1.H2 := Aux.main_proof
