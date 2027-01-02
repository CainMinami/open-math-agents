import OMAReductions.R_oeis_a370662_R2_H2_R1

/-!
For a number n with no carry in the ternary doubling test, no quotient
can end in 2. Keep the upper half of the digits. Its place interval
is narrow enough to determine the exponent of the next power of two.
-/

namespace Lead370662

private lemma ternary {n : ℕ} (small : ∀ j : ℕ, 2*(n%3^j) < 3^j) (i : ℕ) :
    n / 3^i % 3 ≤ 1 := by
  have h := small (i+1)
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self]
  by_contra! bad
  have hmul := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^i)).mp
    (show 2 ≤ n % (3^i * 3) / 3^i from bad)
  omega

private lemma half {n : ℕ} (hn : 3 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 3^(k-1) ≤ n / 3^k ∧ n / 3^k < 3^(k+1) := by
  let k := (Nat.log 3 n + 1)/2
  have pos := Nat.log_pos (by decide : 1 < 3) hn
  have lo : k-1+k ≤ Nat.log 3 n := by unfold k; omega
  have hi : (Nat.log 3 n).succ ≤ k+1+k := by unfold k; omega
  refine ⟨k, by unfold k; omega, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3^k)).mpr
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) lo).trans
      (Nat.pow_log_le_self 3 (by omega))
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^k)).mpr
    rw [← pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) n).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 3) hi)

private lemma forced {r L : ℕ} (hl : L < 2^r) (hu : 2^r ≤ 2*L) :
    r = Nat.log 2 L + 1 := by
  cases r with
  | zero => simp only [pow_zero] at hl hu; omega
  | succ e =>
    have lo : 2^e ≤ L := by rw [pow_succ] at hu; omega
    rw [Nat.log_eq_of_pow_le_of_lt_pow lo hl]

end Lead370662

open Lead370662

theorem OMA.solution : OMA.R_oeis_a370662_R2_H2_R1.H1 := by
  intro r hr h
  let n := 2^r-1
  have ge : 4 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn : 3 ≤ n := by unfold n; omega
  obtain ⟨k, hk, lo, hi⟩ := half hn
  let p := n / 3^k
  have one : 1 ≤ p := le_trans (by exact Nat.succ_le_of_lt (by positivity : 0 < 3^(k-1))) lo
  have bound : 3^k ≤ p*3^k := Nat.le_mul_of_pos_left _ one
  have rest : n % 3^k + p*3^k = n := by
    rw [mul_comm p]
    exact Nat.mod_add_div n _
  have small : 2*(n%3^k) < 3^k := h k
  have eq : n+1 = 2^r := by unfold n; omega
  refine ⟨k, p, hk, lo, hi, ?_, forced (by omega) (by omega), ?_⟩
  · intro i
    unfold p
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact ternary h (k+i)
  · change 2*(n - p*3^k) < 3^k
    omega
