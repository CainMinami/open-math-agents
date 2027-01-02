import OMAReductions.R_mo_268590_R2_H2_R2

/-!
Eliminate all number <= 6560 (which can only occur for b = 2 since 3^8 = 6561) by verified
base-(2, 3, 4) palindrome check, deriving number >= 6561 and splitting into b = 2 (with
at least 13 binary digits) vs b >= 3.
-/

namespace OMA.R_mo_268590_R2_H2_R2_H2_R1

open OMA.S_mo_268590

private def digitsAux (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | k + 1, n => (n % b) :: digitsAux b k (n / b)

private lemma digitsAux_eq (b : ℕ) (hb : 2 ≤ b) :
    ∀ k n : ℕ, n < b ^ k → digitsAux b k n = Nat.digits b n
  | 0, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [digitsAux]
  | k + 1, 0, _ => by simp [digitsAux]
  | k + 1, n + 1, hn => by
    simp only [digitsAux]
    rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < n + 1)]
    congr 1
    apply digitsAux_eq b hb k ((n + 1) / b)
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    simpa [pow_succ] using hn

private def isPalB (b n : ℕ) : Bool :=
  if n % b == 0 then false
  else
    let d := digitsAux b 13 n
    d == d.reverse

private def checkBase2 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n =>
    if isPalB 2 n && isPalB 3 n && isPalB 4 n then false
    else checkBase2 k (n + 1)

private lemma checkBase2_sound :
    ∀ k s n : ℕ, checkBase2 k s = true → s ≤ n → n < s + k →
      ¬ (isPalB 2 n = true ∧ isPalB 3 n = true ∧ isPalB 4 n = true)
  | 0, _, _, _, _, _ => by omega
  | k + 1, s, n, hchk, hle, hlt => by
    unfold checkBase2 at hchk
    split at hchk
    · cases hchk
    · rename_i hne
      by_cases hEq : n = s
      · subst hEq
        rintro ⟨h1, h2, h3⟩
        exact hne (by simp [h1, h2, h3])
      · exact checkBase2_sound k (s + 1) n hchk (by omega) (by omega)

private lemma check_lo : checkBase2 3153 256 = true := by decide +kernel
private lemma check_hi : checkBase2 3153 3409 = true := by decide +kernel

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

private lemma isPalB_of_nontriv {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) (hlt : N < b ^ 13)
    (hp : NontrivPalindrome b N) : isPalB b N = true := by
  have hmod : N % b ≠ 0 := pal_mod_ne_zero hb hN hp.2
  simp only [isPalB, beq_iff_eq, hmod, ↓reduceIte]
  rw [digitsAux_eq b hb 13 N hlt, hp.2]

private lemma pow_eight_le_of_len_ge_nine {b N : ℕ} (hb : 2 ≤ b)
    (hlen : 9 ≤ (b.digits N).length) : b ^ 8 ≤ N := by
  have hN0 : N ≠ 0 := by
    intro h0; subst h0; simp at hlen
  rw [Nat.length_digits b N hb hN0] at hlen
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ Nat.log b N))
    (Nat.pow_log_le_self b hN0)

/-- Base b = 2 with number >= 6561 (forcing at least 13 binary digits). -/
def H1 : Prop :=
  ∀ number : ℕ, 6561 ≤ number →
    ((5 : ℕ).digits number).length + 2 ≤ ((2 : ℕ).digits number).length →
    13 ≤ ((2 : ℕ).digits number).length →
    Odd ((5 : ℕ).digits number).length →
    ¬ (∀ i < 4, NontrivPalindrome (2 + i) number)

/-- Bases b >= 3 with number >= 3^8 = 6561. -/
def H2 : Prop :=
  ∀ number b : ℕ, 3 ≤ b → 6561 ≤ number →
    ((b + 3).digits number).length + 2 ≤ (b.digits number).length →
    b < 3 * ((b.digits number).length - 1) → 9 ≤ (b.digits number).length →
    Odd ((b + 3).digits number).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) number)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H2_R2.H2 := by
  intro h1 h2 number b hb hdrop hbd hlen9 hodd hall
  have hpow8 : b ^ 8 ≤ number := pow_eight_le_of_len_ge_nine hb hlen9
  by_cases hb2 : b = 2
  · subst hb2
    by_cases hle : number ≤ 6560
    · have hp0 : isPalB 2 number = true :=
        isPalB_of_nontriv (by omega) (by omega) (by omega) (by simpa using hall 0 (by omega))
      have hp1 : isPalB 3 number = true :=
        isPalB_of_nontriv (by omega) (by omega) (by omega) (hall 1 (by omega))
      have hp2 : isPalB 4 number = true :=
        isPalB_of_nontriv (by omega) (by omega) (by omega) (hall 2 (by omega))
      by_cases hmid : number < 3409
      · exact checkBase2_sound 3153 256 number check_lo (by omega) (by omega) ⟨hp0, hp1, hp2⟩
      · exact checkBase2_sound 3153 3409 number check_hi (by omega) (by omega) ⟨hp0, hp1, hp2⟩
    · have h6561 : 6561 ≤ number := by omega
      have hlen13 : 13 ≤ ((2 : ℕ).digits number).length := by
        rw [Nat.length_digits 2 number (by omega) (by omega)]
        have : 12 ≤ Nat.log 2 number := Nat.le_log_of_pow_le (by omega) (by omega)
        omega
      exact h1 number h6561 hdrop hlen13 hodd hall
  · have hb3 : 3 ≤ b := by omega
    have h6561 : 6561 ≤ number := by
      have h1' : 3 ^ 8 ≤ b ^ 8 := Nat.pow_le_pow_left hb3 8
      have h2' : 6561 = 3 ^ 8 := by decide
      omega
    exact h2 number b hb3 h6561 hdrop hbd hlen9 hodd hall

end OMA.R_mo_268590_R2_H2_R2_H2_R1
