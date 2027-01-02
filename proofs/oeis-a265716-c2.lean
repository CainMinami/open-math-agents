import OMAStatements.S_oeis_a265716_c2
import Mathlib

open Nat OMA.S_oeis_a265716_c2

namespace OMA.P_oeis_a265716_c2

lemma A003817_eq (n : ℕ) : A003817 n = 2 ^ Nat.size n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [A003817, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    have hle : Nat.size n ≤ Nat.size (n + 1) := Nat.size_le_size (Nat.le_succ n)
    have hlt_n1 : n + 1 < 2 ^ Nat.size (n + 1) := Nat.lt_size_self (n + 1)
    by_cases hi : i < Nat.size (n + 1)
    · rw [decide_eq_true hi]
      by_cases hin : i < Nat.size n
      · rw [decide_eq_true hin, Bool.true_or]
      · have hsn : Nat.size n < Nat.size (n + 1) := by omega
        have h2pow : 2 ^ Nat.size n ≤ n + 1 := by
          have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
          have h2 : ¬ n + 1 < 2 ^ Nat.size n := by
            intro hc
            have := Nat.size_le.mpr hc
            omega
          omega
        have heq : n + 1 = 2 ^ Nat.size n := by
          have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
          omega
        have hisize : i = Nat.size n := by
          have hs_eq : Nat.size (n + 1) = Nat.size n + 1 := by
            rw [heq, Nat.size_pow]
          omega
        subst hisize
        rw [heq, Nat.testBit_two_pow_self, Bool.or_true]
    · rw [decide_eq_false hi]
      have hin : ¬ i < Nat.size n := by omega
      rw [decide_eq_false hin, Bool.false_or]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_n1 (Nat.pow_le_pow_right (by norm_num) (by omega)))

end OMA.P_oeis_a265716_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a265716_c2.main := by
  intro n
  rw [OMA.P_oeis_a265716_c2.A003817_eq]
  by_cases h : n = 0
  · subst h; rfl
  have s : size (2 * n) = _ := size_bit (b := false) (n := n) (by simp [bit, h])
  have p := lt_size.1 (s ▸ lt_succ_self _)
  have q := lt_size_self n
  have t r (g : r < 2 ^ size n) := two_pow_add_eq_or_of_lt g 1
  rw [a, impl, if_neg h, s,
    show 2 ^ succ _ - 1 - n = 2 ^ size n * 1 + (2 ^ size n - 1 - n) by omega,
    show 2 * n = 2 ^ size n * 1 + (2 * n - 2 ^ size n) by omega,
    t _ (by omega), t _ (by omega)]
  ac_rfl
