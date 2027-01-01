import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @sashaMSU
/- Use original_iff and prime_test from R2. The least prime factor
already rules out every composite in the interval with no factor 2 or 3.
No squarefreeness or comparison with proper divisors is needed. -/
open Finset

-- Sum over 1 ≤ i < p, omitting the zero term also in the computation.
private def blockSum (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blockSum e k + (k+1)^e

private lemma blockSum_eq (e k : ℕ) :
    blockSum e k = ∑ i ∈ Ico 1 (k+1), i^e := by
  induction k with
  | zero => simp [blockSum]
  | succ k ih => rw [blockSum, ih, sum_Ico_succ_top (by omega : 1 ≤ k+1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem screened : ∀ i : Fin 307,
    let n := 308 + i.val
    let p := n.minFac
    p ≠ n → 5 ≤ p → ¬ p^2 ∣ blockSum (n-3) (p-1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi odd composite _ _ localBound bad
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have pd := Nat.minFac_dvd n
  have big := (localBound _ hp pd).1
  have ne : n.minFac ≠ n := fun h => composite (h ▸ hp)
  have sq : n^2 ∣ (bernoulli (n-3)).num.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr bad
  have test := OMA.PowerSumRegular284760.prime_test odd hp big pd
    ((OMA.QuarticIff284760.original_iff odd).mpr sq)
  have reject := screened ⟨n-308, by omega⟩
  simp only [show 308 + (n-308) = n by omega] at reject
  apply reject ne big
  rw [blockSum_eq, Nat.sub_add_cancel (by omega : 1 ≤ n.minFac)]
  exact test

