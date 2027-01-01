import OMAReductions.R_mo_268590_R2_H2_R2

/-!
Eliminate b = 2 and b = 4 unconditionally (since b | (b + 4) | number contradicts
NontrivPalindrome b number), deriving number >= 3^8 = 6561 for b = 3 and
number >= 5^8 = 390625 for b >= 5.
-/

namespace OMA.R_mo_268590_R2_H2_R2_H1_R1

open OMA.S_mo_268590

private lemma pal_mod_ne_zero {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N)
    (hpal : (Nat.digits b N).reverse = Nat.digits b N) : N % b ≠ 0 := by
  have hne : Nat.digits b N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits b N).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b (by omega)
  have hhead : (Nat.digits b N).head? = some (N % b) := by
    rw [Nat.digits_def' (by omega : 1 < b) hN]; rfl
  have hget : (Nat.digits b N).getLast? = some ((Nat.digits b N).getLast hne) :=
    List.getLast?_eq_getLast_of_ne_nil hne
  have hrev : (Nat.digits b N).reverse.head? = (Nat.digits b N).getLast? := List.head?_reverse
  rw [hpal, hhead, hget] at hrev
  have heq : N % b = (Nat.digits b N).getLast hne := Option.some.inj hrev
  rw [heq]; exact hlast

private lemma pow_eight_le_of_len_ge_nine {b N : ℕ} (hb : 2 ≤ b)
    (hlen : 9 ≤ (b.digits N).length) : b ^ 8 ≤ N := by
  have hN0 : N ≠ 0 := by
    intro h0; subst h0; simp at hlen
  rw [Nat.length_digits b N hb hN0] at hlen
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ Nat.log b N))
    (Nat.pow_log_le_self b hN0)

/-- Base b = 3 with N >= 3^8 = 6561 and 7 | N. -/
def H1 : Prop :=
  ∀ number : ℕ, 6561 ≤ number →
    ((6 : ℕ).digits number).length < ((3 : ℕ).digits number).length →
    9 ≤ ((3 : ℕ).digits number).length →
    Even ((6 : ℕ).digits number).length → 7 ∣ number →
    ¬ (∀ i < 4, NontrivPalindrome (3 + i) number)

/-- Bases b >= 5 with N >= 5^8 = 390625 and (b + 4) | N. -/
def H2 : Prop :=
  ∀ number b : ℕ, 5 ≤ b → 390625 ≤ number →
    ((b + 3).digits number).length < (b.digits number).length →
    b < 3 * ((b.digits number).length - 1) → 9 ≤ (b.digits number).length →
    Even ((b + 3).digits number).length → b + 4 ∣ number →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) number)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H2_R2.H1 := by
  intro h1 h2 number b hb hdrop hbd hlen9 heven hdvd hall
  have hpow8 : b ^ 8 ≤ number := pow_eight_le_of_len_ge_nine hb hlen9
  have hNpos : 0 < number := lt_of_lt_of_le (Nat.pow_pos (by omega)) hpow8
  have hmod0 : number % b ≠ 0 :=
    pal_mod_ne_zero hb hNpos (by simpa using (hall 0 (by omega)).2)
  have hne2 : b ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ number := dvd_trans (by decide : 2 ∣ 6) hdvd
    exact hmod0 (Nat.mod_eq_zero_of_dvd h2)
  have hne4 : b ≠ 4 := by
    rintro rfl
    have h4 : 4 ∣ number := dvd_trans (by decide : 4 ∣ 8) hdvd
    exact hmod0 (Nat.mod_eq_zero_of_dvd h4)
  by_cases hb3 : b = 3
  · subst hb3
    have h6561 : 6561 ≤ number := by
      have : 6561 = 3 ^ 8 := by decide
      omega
    exact h1 number h6561 hdrop hlen9 heven hdvd hall
  · have hb5 : 5 ≤ b := by omega
    have h390625 : 390625 ≤ number := by
      have h1' : 5 ^ 8 ≤ b ^ 8 := Nat.pow_le_pow_left hb5 8
      have h2' : 390625 = 5 ^ 8 := by decide
      omega
    exact h2 number b hb5 h390625 hdrop hbd hlen9 heven hdvd hall

end OMA.R_mo_268590_R2_H2_R2_H1_R1
