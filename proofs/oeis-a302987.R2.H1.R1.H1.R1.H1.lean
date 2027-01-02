import OMAReductions.R_oeis_a302987_R2_H1_R1_H1_R1

/-!
Work in ZMod q with x = 3 and o = orderOf x. From q ∣ 9^m + 1 we get x^(2m) = -1, so o divides
4m but not 2m (because -1 ≠ 1 for q > 2). Write 4m = o c. Then c is odd, so 4 ∣ o; write o = 4e,
so m = e c and e ∣ m. Also o ∣ q - 1 (Fermat), so 4 ∣ q - 1 and e ∣ q - 1, hence e ∣ d.
Since d ∣ m is odd, 4 d ∣ q - 1. Next (x^(2e))^2 = x^o = 1 and x^(2e) ≠ 1 (o = 4e does not divide 2e),
so x^(2e) = -1. With d = e k and k odd, 9^d = x^(2d) = (x^(2e))^k = -1, so q ∣ 9^d + 1.
Credit: @marcellantal
-/

theorem OMA.solution : OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H1 := by
  intro m q hm hq hq3 hdiv
  show 4 * Nat.gcd m (q - 1) ∣ q - 1 ∧ q ∣ 9 ^ (Nat.gcd m (q - 1)) + 1
  have := Fact.mk hq
  have : Fact (2 < q) := ⟨by omega⟩
  have cop4 : ∀ c : ℕ, Odd c → Nat.Coprime 4 c := fun c hc =>
    Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hc)
  have h9 : (9 : ZMod q) = (3 : ZMod q) ^ 2 := by norm_num
  have hx0 : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h2m : (3 : ZMod q) ^ (2 * m) = -1 := by
    have h : ((9 ^ m + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    rw [pow_mul, ← h9]
    exact eq_neg_of_add_eq_zero_left h
  have h4m : (3 : ZMod q) ^ (4 * m) = 1 := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul, h2m]
    norm_num
  have ho2 : ¬ orderOf (3 : ZMod q) ∣ 2 * m := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one, h2m] at h
    exact ZMod.neg_one_ne_one h
  have hoq : orderOf (3 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one h4m
  have hcodd : Odd c := by
    rcases Nat.even_or_odd c with ⟨c', hc'⟩ | h
    · exfalso
      apply ho2
      refine ⟨c', ?_⟩
      rw [hc'] at hc
      nlinarith
    · exact h
  have h4o : 4 ∣ orderOf (3 : ZMod q) :=
    (cop4 c hcodd).dvd_of_dvd_mul_right ⟨m, by rw [← hc]⟩
  obtain ⟨e, he⟩ := h4o
  have hme : m = e * c := by
    rw [he] at hc
    nlinarith
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hm0 (by rw [hme]; ring)
  have heq : e ∣ q - 1 := dvd_trans (Dvd.intro_left 4 rfl) (he ▸ hoq)
  have hed : e ∣ Nat.gcd m (q - 1) := Nat.dvd_gcd ⟨c, hme⟩ heq
  have hdodd : Odd (Nat.gcd m (q - 1)) := Odd.of_dvd_nat hm (Nat.gcd_dvd_left m (q - 1))
  refine ⟨?_, ?_⟩
  · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop4 _ hdodd)
      (dvd_trans (Dvd.intro (e) he.symm) hoq) (Nat.gcd_dvd_right m (q - 1))
  · have hy2 : (3 : ZMod q) ^ (2 * e) * (3 : ZMod q) ^ (2 * e) = 1 := by
      rw [← pow_add, show 2 * e + 2 * e = 4 * e by ring, ← he]
      exact pow_orderOf_eq_one _
    have hy : (3 : ZMod q) ^ (2 * e) = -1 := by
      rcases mul_self_eq_one_iff.mp hy2 with h | h
      · exfalso
        have h' := orderOf_dvd_of_pow_eq_one h
        rw [he] at h'
        have := Nat.le_of_dvd (by omega) h'
        omega
      · exact h
    obtain ⟨k, hk⟩ := hed
    have hkodd : Odd k := Nat.Odd.of_mul_right (hk ▸ hdodd)
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h9, ← pow_mul, hk, show 2 * (e * k) = 2 * e * k by ring, pow_mul, hy,
      Odd.neg_one_pow hkodd]
    norm_num
