import OMAReductions.R_oeis_a087717_R5_H2_R1_H2_R1_H2_R1

/-!
Idea: among the `p` in `(600, 1200]` satisfying `p ≡ 3 mod 4` with `p`, `2p-1`, `4p-3` prime
there is only `p = 619` (finite check).  For `p = 619` the map `step` reaches the 3-cycle in
16 steps: 619, 1237, 2473, 4945, 989, 43, 85, 17, 33, 11, 21, 7, 13, 25, 5, 9, 3.
Primality is tested through `Nat.minFac` (trial division up to the square root), which stays
cheap for the kernel (`decide +kernel`).
-/

namespace AuxA087717

open OMA.S_oeis_a087717

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && Nat.beq n.minFac n

lemma primeB_spec {n : ℕ} (h : primeB n = true) : n.Prime := by
  rw [primeB] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  exact Nat.prime_def_minFac.mpr h

def goodB (i : ℕ) : Bool :=
  Nat.beq ((601 + i) % 4) 3 && primeB (601 + i) && primeB (2 * (601 + i) - 1) &&
    primeB (4 * (601 + i) - 3)

lemma check619 : (List.range 601).filter goodB = [18] := by
  decide +kernel

lemma np_of_minFac {n q : ℕ} (h : n.minFac = q) (hq : q ≠ n) : ¬ n.Prime := by
  intro hp
  have h1 : n.minFac = n := hp.minFac_eq
  omega

lemma s0 : step 619 = 1237 := by
  have hp : (619:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s1 : step 1237 = 2473 := by
  have hp : (1237:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s2 : step 2473 = 4945 := by
  have hp : (2473:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s3 : step 4945 = 989 := by
  have hmf : (4945:ℕ).minFac = 5 := by decide +kernel
  have hnp : ¬ (4945:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s4 : step 989 = 43 := by
  have hmf : (989:ℕ).minFac = 23 := by decide +kernel
  have hnp : ¬ (989:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s5 : step 43 = 85 := by
  have hp : (43:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s6 : step 85 = 17 := by
  have hmf : (85:ℕ).minFac = 5 := by decide +kernel
  have hnp : ¬ (85:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s7 : step 17 = 33 := by
  have hp : (17:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s8 : step 33 = 11 := by
  have hmf : (33:ℕ).minFac = 3 := by decide +kernel
  have hnp : ¬ (33:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s9 : step 11 = 21 := by
  have hp : (11:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s10 : step 21 = 7 := by
  have hmf : (21:ℕ).minFac = 3 := by decide +kernel
  have hnp : ¬ (21:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s11 : step 7 = 13 := by
  have hp : (7:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s12 : step 13 = 25 := by
  have hp : (13:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s13 : step 25 = 5 := by
  have hmf : (25:ℕ).minFac = 5 := by decide +kernel
  have hnp : ¬ (25:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma s14 : step 5 = 9 := by
  have hp : (5:ℕ).Prime := primeB_spec (by decide +kernel)
  unfold step
  rw [if_pos (Or.inr hp)]

lemma s15 : step 9 = 3 := by
  have hmf : (9:ℕ).minFac = 3 := by decide +kernel
  have hnp : ¬ (9:ℕ).Prime := np_of_minFac hmf (by norm_num)
  unfold step
  rw [if_neg (by rintro (h | h); exact absurd h (by norm_num); exact hnp h)]
  rw [hmf]

lemma orbit619 : (step^[16]) 619 = 3 := by
  calc step^[16] 619 = step^[15] (step 619) := by rw [Function.iterate_succ_apply]
    _ = step^[15] 1237 := by rw [s0]
    _ = step^[14] (step 1237) := by rw [Function.iterate_succ_apply]
    _ = step^[14] 2473 := by rw [s1]
    _ = step^[13] (step 2473) := by rw [Function.iterate_succ_apply]
    _ = step^[13] 4945 := by rw [s2]
    _ = step^[12] (step 4945) := by rw [Function.iterate_succ_apply]
    _ = step^[12] 989 := by rw [s3]
    _ = step^[11] (step 989) := by rw [Function.iterate_succ_apply]
    _ = step^[11] 43 := by rw [s4]
    _ = step^[10] (step 43) := by rw [Function.iterate_succ_apply]
    _ = step^[10] 85 := by rw [s5]
    _ = step^[9] (step 85) := by rw [Function.iterate_succ_apply]
    _ = step^[9] 17 := by rw [s6]
    _ = step^[8] (step 17) := by rw [Function.iterate_succ_apply]
    _ = step^[8] 33 := by rw [s7]
    _ = step^[7] (step 33) := by rw [Function.iterate_succ_apply]
    _ = step^[7] 11 := by rw [s8]
    _ = step^[6] (step 11) := by rw [Function.iterate_succ_apply]
    _ = step^[6] 21 := by rw [s9]
    _ = step^[5] (step 21) := by rw [Function.iterate_succ_apply]
    _ = step^[5] 7 := by rw [s10]
    _ = step^[4] (step 7) := by rw [Function.iterate_succ_apply]
    _ = step^[4] 13 := by rw [s11]
    _ = step^[3] (step 13) := by rw [Function.iterate_succ_apply]
    _ = step^[3] 25 := by rw [s12]
    _ = step^[2] (step 25) := by rw [Function.iterate_succ_apply]
    _ = step^[2] 5 := by rw [s13]
    _ = step^[1] (step 5) := by rw [Function.iterate_succ_apply]
    _ = step^[1] 9 := by rw [s14]
    _ = step^[0] (step 9) := by rw [Function.iterate_succ_apply]
    _ = step^[0] 3 := by rw [s15]
    _ = 3 := by rw [Function.iterate_zero_apply]

end AuxA087717

open AuxA087717

theorem OMA.solution : OMA.R_oeis_a087717_R5_H2_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 hp h2p h4p hmod k hk
  have hi : p - 601 ∈ List.range 601 := List.mem_range.mpr (by omega)
  have hp601 : 601 + (p - 601) = p := by omega
  have hP1 : primeB p = true := by
    rw [primeB]
    simp [hp.two_le, hp.minFac_eq]
  have hP2 : primeB (2 * p - 1) = true := by
    rw [primeB]
    simp [h2p.two_le, h2p.minFac_eq]
  have hP3 : primeB (4 * p - 3) = true := by
    rw [primeB]
    simp [h4p.two_le, h4p.minFac_eq]
  have hf : goodB (p - 601) = true := by
    rw [goodB, hp601]
    simp [hmod, hP1, hP2, hP3]
  have hin : p - 601 ∈ (List.range 601).filter goodB := List.mem_filter.mpr ⟨hi, hf⟩
  rw [check619] at hin
  simp only [List.mem_singleton] at hin
  have hp619 : p = 619 := by omega
  subst hp619
  exact ⟨16, Or.inl AuxA087717.orbit619⟩
