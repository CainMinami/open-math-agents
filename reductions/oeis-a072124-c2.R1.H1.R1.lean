import OMAReductions.R_oeis_a072124_c2_R1
import Mathlib

/-!
A072124, corrected statement, even indices in #426532 by @adavidzh.
Each group of five factors supplies a trailing zero. After deleting
these zeros, a count of 85 ones in just the next k places suffices.
That test needs only the residue of k! modulo 10^(k/5+k).
The threshold for the shorter test is a proposed bound.

Source https://oeis.org/A072124. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a072124_c2_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, k ≤ 66 →
  (Nat.digits 10 (k.factorial / 10^(k/5))).count 1 < 84

def H2 : Prop := ∀ k : ℕ, k % 2 = 0 → 66 < k → k < 1600 →
  (Nat.digits 10 (k.factorial / 10^(k/5))).count 1 ≠ 84

def H3 : Prop := ∀ k : ℕ, k % 2 = 0 → 1600 ≤ k →
  85 ≤ (Nat.digits 10 ((k.factorial % 10^(k/5+k)) / 10^(k/5))).count 1

lemma tens (k : ℕ) : 10^(k/5) ∣ k.factorial := by
  have block (j : ℕ) : 10^j ∣ (5*j).factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_succ]
      exact dvd_trans (Nat.mul_dvd_mul ih (by decide : 10 ∣ Nat.factorial 5))
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  exact dvd_trans (block _) (Nat.factorial_dvd_factorial (by omega))

lemma strip (k : ℕ) :
    (Nat.digits 10 k.factorial).count 1 =
      (Nat.digits 10 (k.factorial / 10^(k/5))).count 1 := by
  obtain ⟨m, hm⟩ := tens k
  have pos : 0 < m := by
    have hp := Nat.factorial_pos k
    by_contra! h
    rw [hm, show m = 0 by omega, mul_zero] at hp
    omega
  rw [hm, Nat.digits_base_pow_mul (by decide) pos, Nat.mul_div_cancel_left _ (by positivity)]
  simp [List.count_replicate]

theorem initial : H1 := by
  intro k hk
  have small : k.factorial / 10^(k/5) < 10^83 := by
    by_cases h : k ≤ 60
    · exact lt_of_le_of_lt (Nat.div_le_self _ _)
        (lt_of_le_of_lt (Nat.factorial_le h) (by decide +kernel : Nat.factorial 60 < 10^83))
    have low : 10^12 ≤ (10:ℕ)^(k/5) := Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact lt_of_le_of_lt (Nat.factorial_le hk)
      (lt_of_lt_of_le (by decide +kernel : Nat.factorial 66 < 10^83 * 10^12)
        (Nat.mul_le_mul_left _ low))
  exact Nat.lt_succ_of_le (List.count_le_length.trans
    ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr small))

lemma window (w n : ℕ) :
    (Nat.digits 10 (n % 10^w)).count 1 ≤ (Nat.digits 10 n).count 1 := by
  induction w generalizing n with
  | zero =>
    rw [pow_zero, Nat.mod_one]
    simp
  | succ w ih =>
    rw [pow_succ']
    by_cases h : n % (10 * 10^w) = 0
    · simp [h]
    have hn : n ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) h,
        Nat.digits_eq_cons_digits_div (by decide) hn,
        List.count_cons, List.count_cons, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    exact Nat.add_le_add_right (ih _) _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a072124_c2_R1.H1 := by
  intro short middle long k he
  rw [strip]
  by_cases hs : k ≤ 66
  · exact (short k hs).ne
  by_cases hm : k < 1600
  · exact middle k he (by omega) hm
  have tail := long k he (by omega)
  rw [pow_add, Nat.mod_mul_right_div_self] at tail
  have lower := tail.trans (window k (k.factorial / 10^(k/5)))
  omega

end OMA.R_oeis_a072124_c2_R1_H1_R1
