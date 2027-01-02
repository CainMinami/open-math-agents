import OMAReductions.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1_H2_R1

/-!
OEIS A060324, even inputs in (24000, 48000].
M. M. Conroy reports a numerical check for n < 10^9 in "A sequence related to a
conjecture of Schinzel" (J. Integer Seq. 4, 2001). Here the kernel checks this band.
-/

-- Adapted from the preceding band by @DavetheSlayer (PR #408093).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/963aad8589832858a3dd3d7156857536303e47b8/proofs/oeis-a060324.R2.H1.R1.H4.R1.H2.R1.H1.lean (via LTS Wiki)
namespace A060324Even48000

open OMA.S_oeis_a060324

-- We only need a covering list, not the least witness at each input.
private def candidates : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 107, 109, 113, 131, 137, 139, 149, 151, 167, 173,
   179, 191, 197, 239, 317]

private lemma prime_candidates : ∀ q ∈ candidates, q.Prime := by
  have h : candidates.all (fun q => decide (2 ≤ q ∧ q.minFac = q)) = true := by
    decide +kernel
  intro q hq
  exact Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp h q hq))

-- Any nontrivial divisor up to the square root would also divide 3400!.
private def test (n q : ℕ) : Bool :=
  let p := n * (q + 1) - 1
  decide (2 ≤ p ∧ p < 3400 ^ 2 ∧ Nat.gcd p (Nat.factorial 3400) = 1)

private lemma test_sound {n q : ℕ} (hq : q ∈ candidates) (h : test n q = true) :
    Good n q := by
  simp only [test, decide_eq_true_eq] at h
  obtain ⟨lo, hi, cop⟩ := h
  refine ⟨prime_candidates q hq, Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩⟩
  intro d hd hs hdiv
  have bound : Nat.sqrt (n * (q + 1) - 1) < 3400 := Nat.sqrt_lt.mpr hi
  have hfac : d ∣ Nat.factorial 3400 := Nat.dvd_factorial (by omega) (by omega)
  have hdvd := Nat.dvd_gcd hdiv hfac
  rw [cop] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

-- Index i represents the even number 24002 + 2*i.
private def checkBand : ℕ → Bool
  | 0 => true
  | i + 1 => candidates.any (test (24002 + 2 * i)) && checkBand i

private lemma checkBand_sound (m : ℕ) (h : checkBand m = true) :
    ∀ i < m, ∃ q, Good (24002 + 2 * i) q := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [checkBand, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 i hlt
    · obtain ⟨q, hq, ht⟩ := List.any_eq_true.mp h.1
      exact ⟨q, test_sound hq ht⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
private lemma verified : checkBand 12000 = true := by
  decide +kernel

end A060324Even48000

open A060324Even48000 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  rintro n hlo hhi ⟨k, hk⟩
  have h := checkBand_sound 12000 verified (k - 12001) (by omega)
  rwa [show 24002 + 2 * (k - 12001) = n by omega] at h
