import OMAReductions.R_mse_2410720_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @Andyi955

private def nodiv (n start fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    if n % start == 0 then false else nodiv n (start + 1) fuel

private lemma nodiv_ok {n start fuel : ℕ} (h : nodiv n start fuel = true) {k : ℕ}
    (hk1 : start ≤ k) (hk2 : k < start + fuel) : n % k ≠ 0 := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [nodiv] at h
    cases hmod : n % start == 0 with
    | true =>
      simp [hmod] at h
    | false =>
      have hne : n % start ≠ 0 := by
        intro heq
        have : (n % start == 0) = true := by simpa [beq_iff_eq] using heq
        rw [this] at hmod
        cases hmod
      simp [hmod] at h
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hklt
      · exact hne
      · exact ih h (Nat.succ_le_of_lt hklt) (by omega)

private lemma s00 : nodiv 6007597 2 200 = true := by decide +kernel
private lemma s01 : nodiv 6007597 202 200 = true := by decide +kernel
private lemma s02 : nodiv 6007597 402 200 = true := by decide +kernel
private lemma s03 : nodiv 6007597 602 200 = true := by decide +kernel
private lemma s04 : nodiv 6007597 802 200 = true := by decide +kernel
private lemma s05 : nodiv 6007597 1002 200 = true := by decide +kernel
private lemma s06 : nodiv 6007597 1202 200 = true := by decide +kernel
private lemma s07 : nodiv 6007597 1402 200 = true := by decide +kernel
private lemma s08 : nodiv 6007597 1602 200 = true := by decide +kernel
private lemma s09 : nodiv 6007597 1802 200 = true := by decide +kernel
private lemma s10 : nodiv 6007597 2002 200 = true := by decide +kernel
private lemma s11 : nodiv 6007597 2202 200 = true := by decide +kernel
private lemma s12 : nodiv 6007597 2402 50 = true := by decide +kernel

private lemma no_div (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ 2451) : 6007597 % k ≠ 0 := by
  have hq : (k - 2) / 200 ≤ 12 := by omega
  interval_cases hdiv : (k - 2) / 200
  · exact nodiv_ok s00 hk2 (by omega)
  · exact nodiv_ok s01 (by omega) (by omega)
  · exact nodiv_ok s02 (by omega) (by omega)
  · exact nodiv_ok s03 (by omega) (by omega)
  · exact nodiv_ok s04 (by omega) (by omega)
  · exact nodiv_ok s05 (by omega) (by omega)
  · exact nodiv_ok s06 (by omega) (by omega)
  · exact nodiv_ok s07 (by omega) (by omega)
  · exact nodiv_ok s08 (by omega) (by omega)
  · exact nodiv_ok s09 (by omega) (by omega)
  · exact nodiv_ok s10 (by omega) (by omega)
  · exact nodiv_ok s11 (by omega) (by omega)
  · exact nodiv_ok s12 (by omega) (by omega)

private lemma witness_prime : Nat.Prime (2451 ^ 2 + 14 ^ 2) := by
  have hn : 2451 ^ 2 + 14 ^ 2 = 6007597 := by decide
  rw [hn, Nat.prime_def_le_sqrt]
  refine ⟨by decide, ?_⟩
  intro m hm2 hsqrt
  rw [Nat.le_sqrt] at hsqrt
  have hm : m ≤ 2451 := by
    by_contra hlt
    have hge : 2452 ≤ m := by omega
    have hsq : 2452 * 2452 ≤ m * m := Nat.mul_le_mul hge hge
    have big : 2452 * 2452 = 6012304 := by decide
    omega
  have hmod : 6007597 % m ≠ 0 := no_div m hm2 hm
  intro hdvd
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mse_2410720_R1_H2_R1_H4_R1.H1 := by
  intro m hm hm4
  subst hm4
  exact ⟨14, by decide, by decide, witness_prime⟩
