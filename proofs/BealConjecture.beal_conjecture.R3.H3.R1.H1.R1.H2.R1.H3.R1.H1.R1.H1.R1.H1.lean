import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Step `BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1`: for a ≤ 75,
(a^k + b^k)/(a + b) = t^r with r = k an odd prime other than 3 and 7, a + b = s^k, a, b > 0
coprime and k ∣ a*b is impossible.

Idea: k is odd, so a + b ∣ a^k + b^k, and a^k + b^k = (a + b) * t^k = (s*t)^k = c^k with
c = s*t > b.  Hence a^k = c^k - b^k ≥ (b+1)^k - b^k ≥ b^{k-1}.  If k ≥ 11 and b ≥ 148 then
148^{k-1} ≤ b^{k-1} ≤ a^k ≤ 75^k < 148^{k-1}, so b ≤ 147 and a + b ≤ 75 + 147 = 222, while
s ≥ 2 gives 2048 = 2^11 ≤ 2^k ≤ s^k = a + b, a contradiction; so k = 5.  Then
(b+1)^5 - b^5 = 5b^4 + 10b^3 + 10b^2 + 5b + 1 ≥ 5 b^4, so 5 b^4 ≤ a^5 ≤ 75^5 gives
b ≤ 147 again, a + b ≤ 222 < 3^5 = 243, so s = 2 and a + b = 32.  From 5 ∣ a*b and
gcd a b = 1 and a + b = 32 the pair is (5,27), (7,25), (15,17) or reversed; there
(a^5 + b^5)/32 is 448501, 305701 or 68101, each strictly between two consecutive fifth
powers (13^5 < 448501 < 14^5, 12^5 < 305701 < 13^5, 9^5 < 68101 < 10^5), never t^5.
-/

namespace Aux

lemma step_ge {b k : Nat} (hk : 1 ≤ k) : b ^ k + b ^ (k - 1) ≤ (b + 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmono : b ^ j ≤ (b + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ b) j
  calc b ^ (j + 1) + b ^ j = b ^ j * (b + 1) := by rw [pow_succ]; ring
    _ ≤ (b + 1) ^ j * (b + 1) := Nat.mul_le_mul_right _ hmono
    _ = (b + 1) ^ (j + 1) := by rw [pow_succ]

lemma key_ge_11 {k : Nat} (hk : 11 ≤ k) : 75 ^ k < 148 ^ (k - 1) := by
  have h1 : k - 1 = 10 + (k - 11) := by omega
  have h2 : k = 11 + (k - 11) := by omega
  have h3 : 148 ^ (k - 1) = 148 ^ 10 * 148 ^ (k - 11) := by
    conv_lhs => rw [h1]
    rw [pow_add]
  have h4 : 75 ^ (k - 11) ≤ 148 ^ (k - 11) := Nat.pow_le_pow_left (by decide) _
  have h5 : 75 ^ k = 75 ^ 11 * 75 ^ (k - 11) := by
    conv_lhs => rw [h2]
    rw [pow_add]
  have h6 : 75 ^ 11 < 148 ^ 10 := by norm_num
  have hpos : 0 < 75 ^ (k - 11) := Nat.pow_pos (by decide)
  rw [h3, h5]
  calc 75 ^ 11 * 75 ^ (k - 11) < 148 ^ 10 * 75 ^ (k - 11) :=
        Nat.mul_lt_mul_of_pos_right h6 hpos
    _ ≤ 148 ^ 10 * 148 ^ (k - 11) := Nat.mul_le_mul_left _ h4

lemma fifth_ne {t Q lo : Nat} (h1 : lo ^ 5 < Q) (h2 : Q < (lo + 1) ^ 5) : t ^ 5 ≠ Q := by
  intro h
  have ha : lo < t := by
    by_contra hc
    have hle : t ≤ lo := by omega
    have := Nat.pow_le_pow_left hle 5
    omega
  have hb : t < lo + 1 := by
    by_contra hc
    have hge : lo + 1 ≤ t := by omega
    have := Nat.pow_le_pow_left hge 5
    omega
  omega

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro a b k r s t ha ha0 hb hcop hk hodd hk7 hk3 hr hnotdiv hsum hrk ht hkab
  by_contra heq
  rw [hrk] at heq hsum
  have hk5 : 5 ≤ k := by
    have h2 := hk.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  have hs2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 0 ∨ s = 1 := by omega
    rcases hs1 with h0 | h1
    · rw [h0, Nat.zero_pow (by omega : 0 < k)] at hsum; omega
    · rw [h1, Nat.one_pow] at hsum; omega
  have hdiv : a + b ∣ a ^ k + b ^ k := hodd.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hck : a ^ k + b ^ k = (s * t) ^ k := by
    have hc := Nat.mul_div_cancel' hdiv
    rw [← hc, heq, hsum, Nat.mul_pow]
  have hcb : b < s * t := by
    by_contra hle
    have h1 : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    omega
  have hbpow : b ^ (k - 1) ≤ a ^ k := by
    have h1 := Aux.step_ge (b := b) (k := k) (by omega)
    have h2 : (b + 1) ^ k ≤ (s * t) ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  have hk5' : k = 5 := by
    by_contra hkne
    have hk11 : 11 ≤ k := by
      have hk9 : k ≠ 9 := by
        intro h
        rw [h] at hk
        exact absurd hk (by decide)
      rcases hodd with ⟨m, hm⟩
      omega
    have hb147 : b ≤ 147 := by
      by_contra hb1
      have hb148 : 148 ≤ b := by omega
      have h1 : 148 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb148 (k - 1)
      have h2 := Aux.key_ge_11 hk11
      have h3 : a ^ k ≤ 75 ^ k := Nat.pow_le_pow_left ha k
      omega
    have hbig : 2048 ≤ a + b := by
      have h1 : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      have h2 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk11
      have h2' : 2048 ≤ 2 ^ k := by
        rw [show (2 : Nat) ^ 11 = 2048 by norm_num] at h2
        exact h2
      omega
    omega
  subst hk5'
  have hb147 : b ≤ 147 := by
    by_contra hb1
    have hb148 : 148 ≤ b := by omega
    have hbd : 5 * b ^ 4 ≤ a ^ 5 := by
      have h1 : (b + 1) ^ 5 ≤ (s * t) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have h2 : (b + 1) ^ 5 = b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1 := by
        ring
      omega
    have h4 : 148 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb148 4
    have h5 : a ^ 5 ≤ 75 ^ 5 := Nat.pow_le_pow_left ha 5
    have h6 : 75 ^ 5 < 5 * 148 ^ 4 := by norm_num
    have h7 : 5 * 148 ^ 4 ≤ 5 * b ^ 4 := Nat.mul_le_mul_left 5 h4
    omega
  have hs_le : s ≤ 2 := by
    by_contra h3
    have hs3 : 3 ≤ s := by omega
    have h1 : 3 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs3 5
    omega
  have hs_eq : s = 2 := by omega
  have hab : a + b = 32 := by rw [hsum, hs_eq]; norm_num
  have h5 := (by decide : Nat.Prime 5).dvd_mul.mp hkab
  rcases h5 with h5a | h5b
  · obtain ⟨m, rfl⟩ := h5a
    have hm1 : 1 ≤ m := by omega
    have hm6 : m ≤ 6 := by omega
    interval_cases m
    · have hb27 : b = 27 := by omega
      subst hb27
      have h : t ^ 5 = 448501 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 448501) (lo := 13) (by norm_num) (by norm_num) h
    · have hb22 : b = 22 := by omega
      subst hb22
      exact absurd hcop (by decide)
    · have hb17 : b = 17 := by omega
      subst hb17
      have h : t ^ 5 = 68101 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 68101) (lo := 9) (by norm_num) (by norm_num) h
    · have hb12 : b = 12 := by omega
      subst hb12
      exact absurd hcop (by decide)
    · have hb7 : b = 7 := by omega
      subst hb7
      have h : t ^ 5 = 305701 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 305701) (lo := 12) (by norm_num) (by norm_num) h
    · have hb2 : b = 2 := by omega
      subst hb2
      exact absurd hcop (by decide)
  · obtain ⟨m, rfl⟩ := h5b
    have hm1 : 1 ≤ m := by omega
    have hm6 : m ≤ 6 := by omega
    interval_cases m
    · have ha27 : a = 27 := by omega
      subst ha27
      have h : t ^ 5 = 448501 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 448501) (lo := 13) (by norm_num) (by norm_num) h
    · have ha22 : a = 22 := by omega
      subst ha22
      exact absurd hcop (by decide)
    · have ha17 : a = 17 := by omega
      subst ha17
      have h : t ^ 5 = 68101 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 68101) (lo := 9) (by norm_num) (by norm_num) h
    · have ha12 : a = 12 := by omega
      subst ha12
      exact absurd hcop (by decide)
    · have ha7 : a = 7 := by omega
      subst ha7
      have h : t ^ 5 = 305701 := by rw [← heq]; norm_num
      exact Aux.fifth_ne (Q := 305701) (lo := 12) (by norm_num) (by norm_num) h
    · have ha2 : a = 2 := by omega
      subst ha2
      exact absurd hcop (by decide)
