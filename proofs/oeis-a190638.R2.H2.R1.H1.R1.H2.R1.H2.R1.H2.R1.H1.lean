import OMAReductions.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step H1 of the reduction oeis-a190638.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 (band
`1200 < p ≤ 2400`): nothing meets all the hypotheses.

Indeed `p ^ e ∣ 2 ^ (p - 1) - 1` with `2 ≤ e` forces `p * p ∣ 2 ^ (p - 1) - 1`, so `p` would be
a base-2 Wieferich prime.  A kernel-checked sieve over the numbers `p` in `(1200, 2400]` shows
that each of them is either divisible by some `d` with `2 ≤ d < 50` or satisfies
`2 ^ (p - 1) % (p * p) ≠ 1`; a prime `p` in the band is in the second case, contradiction.
-/

-- `powMod` and `powMod_eq` are taken from the proof of oeis-a321576.R2.H2.R1.H1.R1.H2 (Credit: @ordinarybob)

private def powMod (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * b) % m
termination_by e

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      unfold powMod
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt]
      set k := (e + 1) / 2
      have hsq : b ^ k % m * (b ^ k % m) % m = b ^ (2 * k) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      split_ifs with heven
      · dsimp only
        rw [hsq, show 2 * k = e + 1 by omega]
      · dsimp only
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, show 2 * k + 1 = e + 1 by omega]

/-- Every `p ∈ (1200, 2400]` has a divisor `d` with `2 ≤ d < 50`, or is not a base-2 Wieferich
prime. -/
private def ok : Bool :=
  (List.range 2401).all fun p =>
    (p ≤ 1200) || (List.range 50).any (fun d => 2 ≤ d && p % d == 0) ||
      ¬ (powMod 2 (p - 1) (p * p) = 1)

private lemma ok_ok : ok = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p e hlo hhi hp he hmod hdvd hmin hnot hterm
  have hok := List.all_eq_true.mp ok_ok p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hok
  rcases hok with (h | ⟨d, hdr, hd2, hdvd'⟩) | hpow
  · omega
  · exfalso
    have hdlt : d < p := by
      have := List.mem_range.mp hdr
      omega
    have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero (by simpa using hdvd')
    rcases hp.eq_one_or_self_of_dvd d hdv with h1 | h2
    · omega
    · omega
  · exfalso
    apply hpow
    rw [powMod_eq]
    have h2 : p * p ∣ 2 ^ (p - 1) - 1 := by
      have hpe : p * p ∣ p ^ e := by
        obtain ⟨t, ht⟩ : ∃ t, e = t + 2 := ⟨e - 2, by omega⟩
        rw [ht, pow_add]
        exact ⟨p ^ t, by ring⟩
      exact hpe.trans hdvd
    have hm1 : 1 ≡ 2 ^ (p - 1) [MOD p * p] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2 ^ (p - 1))).mpr h2
    have hp1 : 1 < p * p := by nlinarith
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp1] at hm1
    exact hm1.symm
