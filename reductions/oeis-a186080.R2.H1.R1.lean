import OMAReductions.R_oeis_a186080_R2

/-!
Reversing before carrying overestimates the reverse after carrying.
A unit carry costs 9 in the digit sum and contributes 99 times a
decimal place value to this overestimate. This gives two separate
obstructions, one for minimal width and one for wider powers.
-/
namespace OMA.R_oeis_a186080_R2_H1_R1
open Nat OMA.S_oeis_a186080

private theorem last_digit {n : ℕ} (hn : 0 < n) (hp : IsPalindrome n) : ¬ 10 ∣ n := by
  have hl := getLast_digit_ne_zero 10 hn.ne'
  have hs : ∀ a ∈ digits 10 n, a < 10 := fun _ hx => digits_lt_base (by decide) hx
  have hv := ofDigits_digits 10 n
  unfold IsPalindrome at hp
  cases h : digits 10 n with
  | nil =>
    rw [h] at hv
    simp at hv
    omega
  | cons b B =>
    rw [h] at hp hv hs
    have hub : b < 10 := hs b (by simp)
    have hb : b ≠ 0 := by
      have aux : ∀ (L : List ℕ) (hne : L ≠ []), L.reverse = b :: B → L.getLast hne ≠ 0 → b ≠ 0 := by
        intro L hne he hlast
        have he' : L = B.reverse ++ [b] := by rw [← List.reverse_reverse L, he]; simp
        subst L
        simpa using hlast
      exact aux _ _ (by rw [h]; exact hp) hl
    rw [ofDigits_cons] at hv
    omega

def H1 : Prop :=
  ∀ k d s : ℕ, (digits 10 k).length = d+1 → (digits 10 (k^4)).length = 4*d+1+s →
    ∃ u t : ℕ,
      10^s * (ofDigits 10 (digits 10 k).reverse)^4 =
        ofDigits 10 (digits 10 (k^4)).reverse + 99*t ∧
      (digits 10 k).sum^4 = (digits 10 (k^4)).sum + 9*u ∧ u ≤ t ∧ (u = 0 → t = 0)

def H2 : Prop :=
  ∀ k d u t : ℕ, (digits 10 k).length = d+1 → (digits 10 (k^4)).length = 4*d+1 →
    k < ofDigits 10 (digits 10 k).reverse → 0 < u → u ≤ t →
    (ofDigits 10 (digits 10 k).reverse)^4 = k^4 + 99*t →
    (digits 10 k).sum^4 = (digits 10 (k^4)).sum + 9*u →
    ¬ IsPalindrome (k^4)

def H3 : Prop :=
  ∀ k d s u t : ℕ, (digits 10 k).length = d+1 → (digits 10 (k^4)).length = 4*d+1+s →
    1 ≤ s → s ≤ 3 → ofDigits 10 (digits 10 k).reverse ≠ k → 0 < u → u ≤ t →
    10^s * (ofDigits 10 (digits 10 k).reverse)^4 = k^4 + 99*t →
    (digits 10 k).sum^4 = (digits 10 (k^4)).sum + 9*u →
    ¬ IsPalindrome (k^4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a186080_R2.H1 := by
  intro h₁ h₂ h₃ k hk hn hp
  have hbase : 1 < 10 := by decide
  have hpos : 0 < (digits 10 k).length :=
    (lt_digits_length_iff hbase k).mpr (by rw [pow_zero]; omega)
  obtain ⟨d,hd⟩ : ∃ d : ℕ, (digits 10 k).length = d+1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hlo : 4*d < (digits 10 (k^4)).length := by
    apply (lt_digits_length_iff hbase _).mpr
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((lt_digits_length_iff hbase k).mp (by omega)) _
  have hhi : (digits 10 (k^4)).length ≤ 4*(d+1) := by
    apply (digits_length_le_iff hbase _).mpr
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left ((digits_length_le_iff hbase k).mp hd.le) (by decide)
  obtain ⟨s,hm⟩ := Nat.exists_eq_add_of_le (show 4*d+1 ≤ (digits 10 (k^4)).length by omega)
  obtain ⟨u,t,he,hs,hle,hz⟩ := h₁ k d s hd hm
  have hr : ofDigits 10 (digits 10 k).reverse ≠ k := by
    intro h
    apply hn
    exact ofDigits_inj_of_len_eq hbase List.length_reverse
      (fun _ hx => digits_lt_base hbase (List.mem_reverse.mp hx)) (fun _ hx => digits_lt_base hbase hx)
      (h.trans (ofDigits_digits 10 k).symm)
  have hp' : (digits 10 (k^4)).reverse = digits 10 (k^4) := hp
  rw [hp', ofDigits_digits] at he
  by_cases h0 : s = 0
  · subst s
    rw [pow_zero, one_mul] at he
    have hgt : k < ofDigits 10 (digits 10 k).reverse := by
      by_contra! hle'
      have := Nat.pow_lt_pow_left (lt_of_le_of_ne hle' hr) (by decide : 4 ≠ 0)
      omega
    have ht := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)
    exact h₂ k d u t hd (by omega) hgt (by omega) hle he hs hp
  · have ht : 0 < t := by
      by_contra! hh
      rw [show t=0 by omega, mul_zero, add_zero] at he
      apply last_digit (pow_pos hk 4) hp
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ h0) _
    exact h₃ k d s u t hd hm (by omega) (by omega) hr (by omega) hle he hs hp

end OMA.R_oeis_a186080_R2_H1_R1

