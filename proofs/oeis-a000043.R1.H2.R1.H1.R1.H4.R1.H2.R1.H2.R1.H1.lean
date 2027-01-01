import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-!
For 603 <= k <= 1204 the hypotheses exclude every k except 1105 = 5*13*17: primes, multiples of 3,
the shape 2^a + 1, and the base-2 pseudoprime test k | 2^k - 2 remove all others. For k = 1105 the
congruence fails modulo q = 145295143558111, a divisor of 2^65 - 1 and hence of 2^1105 - 1; the power
is evaluated by binary exponentiation over its 1105-bit exponent.
-/

namespace Aux

/-- Binary digits (least significant first) of `n`, with `k` bits of fuel. -/
def bitsGo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else (n % 2) :: bitsGo k (n / 2)

lemma bitsGo_le_one : ∀ k n b, b ∈ bitsGo k n → b ≤ 1 := by
  intro k
  induction k with
  | zero => intro n b h; simp [bitsGo] at h
  | succ k ih =>
    intro n b h
    simp only [bitsGo] at h
    split_ifs at h with h0
    · simp at h
    · rcases List.mem_cons.mp h with rfl | h
      · have := Nat.mod_lt n (show 0 < 2 by decide); omega
      · exact ih (n / 2) b h

lemma bitsGo_ofDigits : ∀ k n, n < 2 ^ k → Nat.ofDigits 2 (bitsGo k n) = n := by
  intro k
  induction k with
  | zero => intro n h; simp [bitsGo]; omega
  | succ k ih =>
    intro n h
    simp only [bitsGo]
    split_ifs with h0
    · simp [h0]
    · rw [Nat.ofDigits_cons, ih (n / 2) (by omega)]
      omega

/-- Square-and-multiply over a list of binary digits, most significant first. -/
def bpowL (M : Type*) [CommMonoid M] (a : M) : List ℕ → M → M
  | [], acc => acc
  | b :: t, acc => bpowL M a t (if b = 1 then acc * acc * a else acc * acc)

/-- Binary exponentiation in a commutative monoid. -/
def bpow (M : Type*) [CommMonoid M] (a : M) (n : ℕ) : M :=
  bpowL M a (bitsGo 1200 n).reverse 1

lemma bpowL_spec (M : Type*) [CommMonoid M] (a : M) :
    ∀ (l : List ℕ) (acc : M), (∀ b ∈ l, b ≤ 1) →
      bpowL M a l acc = acc ^ (2 ^ l.length) * a ^ (Nat.ofDigits 2 l.reverse) := by
  intro l
  induction l with
  | nil => intro acc _; simp [bpowL]
  | cons b t ih =>
    intro acc hl
    have ht : ∀ c ∈ t, c ≤ 1 := fun c hc => hl c (List.mem_cons_of_mem b hc)
    have hb : b ≤ 1 := hl b List.mem_cons_self
    have hof : Nat.ofDigits 2 (b :: t).reverse
        = Nat.ofDigits 2 t.reverse + 2 ^ t.length * b := by
      rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
    have hlen : (b :: t).length = t.length + 1 := rfl
    have htwo : 2 ^ t.length + 2 ^ t.length = 2 ^ (b :: t).length := by
      rw [hlen, pow_succ]; ring
    simp only [bpowL]
    split_ifs with h1
    · rw [h1] at hof htwo ⊢
      rw [ih (acc * acc * a) ht, hof]
      have hA : (acc * acc * a) ^ 2 ^ t.length
          = acc ^ (2 ^ t.length + 2 ^ t.length) * a ^ 2 ^ t.length := by
        rw [mul_pow, mul_pow, ← pow_add]
      have hB : a ^ 2 ^ t.length * a ^ Nat.ofDigits 2 t.reverse
          = a ^ (Nat.ofDigits 2 t.reverse + 2 ^ t.length) := by
        rw [← pow_add, add_comm]
      rw [hA, htwo, mul_assoc, hB, mul_one]
    · have hb0 : b = 0 := by omega
      rw [hb0] at htwo hof ⊢
      rw [ih (acc * acc) ht, hof, mul_pow, ← pow_add, htwo, Nat.mul_zero, add_zero]

lemma bpow_spec (M : Type*) [CommMonoid M] (a : M) (n : ℕ) (hn : n < 2 ^ 1200) :
    bpow M a n = a ^ n := by
  unfold bpow
  rw [bpowL_spec M a _ 1 (by
    intro b hb
    rw [List.mem_reverse] at hb
    exact bitsGo_le_one 1200 n b hb)]
  rw [List.reverse_reverse, bitsGo_ofDigits 1200 n hn, one_pow, one_mul]

/-- If `2^k % k` is not `2` then `k` does not divide `2^k - 2`. -/
lemma not_dvd_pseudo (k : ℕ) (hk2 : 2 < k) (hne : 2 ^ k % k ≠ 2) : ¬ (k ∣ 2 ^ k - 2) := by
  intro hdvd
  apply hne
  have hle : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have h1 : 2 ^ k = (2 ^ k - 2) + 2 := by omega
  rw [h1, hq, add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hk2

set_option maxRecDepth 20000 in
/-- The congruence fails at `k = 1105` modulo `q = 145295143558111`. -/
lemma fail1105 (hk0 : 1105 ≤ 1200) :
    ¬ ((1105 - 1 : ℕ) ^ (2 ^ 1105 - 2) ≡ 1 [MOD (2 ^ 1105 - 1) * 1105 ^ 2]) := by
  intro hcong
  have hq : 145295143558111 ∣ (2 ^ 1105 - 1) * 1105 ^ 2 := by
    apply dvd_mul_of_dvd_left
    have h1 : 145295143558111 ∣ 2 ^ 65 - 1 := by
      decide +kernel
    exact h1.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (m := 65) (k := 1105) (by norm_num))
  have hmod := Nat.ModEq.of_dvd hq hcong
  have hbound : 2 ^ 1105 - 2 < 2 ^ 1200 := by
    have hle : 2 ^ 1105 ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by decide) hk0
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) hle
  have hne : bpow (ZMod 145295143558111) 1104 (2 ^ 1105 - 2) ≠ 1 := by
    have hb : bpow (ZMod 145295143558111) 1104 (2 ^ 1105 - 2)
        = bpow (ZMod 145295143558111) 1104 (bpow ℕ 2 1105 - 2) := by
      rw [bpow_spec ℕ 2 1105 (by decide)]
    rw [hb]
    decide +kernel
  apply hne
  rw [bpow_spec (ZMod 145295143558111) 1104 (2 ^ 1105 - 2) hbound]
  have h1 : (1104 : ZMod 145295143558111) = ((1105 - 1 : ℕ) : ZMod 145295143558111) := by
    norm_num
  rw [h1, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

end Aux

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 605 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 611 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 623 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 625 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 629 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 635 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 637 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 649 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 655 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 665 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 667 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 671 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 679 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 685 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 689 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 695 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 697 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 703 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 707 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 713 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 715 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 721 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 725 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 731 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 737 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 745 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 749 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 755 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 763 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 767 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 775 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 779 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 781 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 785 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 791 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 793 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 799 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 803 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 805 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 815 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 817 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 833 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 835 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 841 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 845 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 847 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 851 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 865 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 869 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 871 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 875 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 889 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 893 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 895 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 899 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 901 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 905 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 913 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 917 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 923 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 925 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 931 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 935 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 943 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 949 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 955 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 959 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 961 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 965 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 973 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 979 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 985 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 989 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 995 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1001 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1003 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1007 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1015 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd ⟨10, by norm_num⟩ hna
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1027 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1037 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1043 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1045 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1055 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1057 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1067 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1073 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1075 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1079 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1081 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1085 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1099 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact Aux.fail1105 (by norm_num)
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1111 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1115 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1121 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1127 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1133 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1135 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1139 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1141 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1145 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1147 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1157 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1159 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1165 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1169 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1175 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1177 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1183 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1189 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1195 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (Aux.not_dvd_pseudo 1199 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
