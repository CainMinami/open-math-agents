import OMAStatements.S_oeis_a081739_c2
import Mathlib

/-!
The statement fails at n = 33. Write m = 2^34 and B = B_m. By von Staudt-Clausen, B plus
1/2 + 1/3 + 1/5 + 1/17 + 1/257 + 1/65537 is an integer z (2^32 + 1 is not prime and no other
2^e + 1 with e at most 34 is prime), so the reduced numerator of B is z D - 9415110953 with
D = 2 (2^32 - 1). Faulhaber's formula for 0^m + 1^m gives 2 B - 1 as minus the sum over i < m of
B_i C(m+1,i) 2^(m+1-i) / (m+1), and each term is 2^33 times a rational with odd denominator
(2 B_i has odd denominator, again by von Staudt-Clausen). Hence the numerator is congruent to
2^32 - 1 modulo 2^33, and numerator + 1 is not divisible by 2^33.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081739_c2.main) := by
  have L : ∀ (x : ℚ) (b a : ℕ), Odd b → x * b = a → Odd x.den := by
    intro x b a hb h
    have h1 : (x.num : ℚ) * b = a * x.den := by
      rw [← Rat.mul_den_eq_num x]
      linear_combination (x.den : ℚ) * h
    have h2 : x.num * (b : ℤ) = a * x.den := by exact_mod_cast h1
    have h3 : x.num.natAbs * b = a * x.den := by
      have := congrArg Int.natAbs h2
      simpa [Int.natAbs_mul] using this
    have h4 : x.den ∣ b * x.num.natAbs := ⟨a, by rw [mul_comm b, h3, mul_comm]⟩
    exact hb.of_dvd_nat ((x.reduced.symm).dvd_of_dvd_mul_right h4)
  have Iint : ∀ n : ℤ, Odd ((n : ℚ)).den := fun n => by simp
  have Inat : ∀ n : ℕ, Odd ((n : ℚ)).den := fun n => by simp
  have Iadd : ∀ x y : ℚ, Odd x.den → Odd y.den → Odd (x + y).den :=
    fun x y hx hy => (hx.mul hy).of_dvd_nat (Rat.add_den_dvd x y)
  have Imul : ∀ x y : ℚ, Odd x.den → Odd y.den → Odd (x * y).den :=
    fun x y hx hy => (hx.mul hy).of_dvd_nat (Rat.mul_den_dvd x y)
  have H1 : ∀ i, Odd (2 * bernoulli i).den := by
    intro i
    by_cases hi1 : i = 1
    · subst hi1
      rw [bernoulli_one, show (2 : ℚ) * (-1 / 2) = ((-1 : ℤ) : ℚ) by norm_num]
      exact Iint _
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨k, rfl⟩ := he.two_dvd
      obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
      have e : 2 * bernoulli (2 * k) = ((2 * z : ℤ) : ℚ) + ((-1 : ℤ) : ℚ) *
          ∑ p ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k),
            2 * ((1 : ℚ) / p) := by
        rw [← Finset.mul_sum]
        push_cast
        linear_combination (-2 : ℚ) * hz
      rw [e]
      refine Iadd _ _ (Iint _) (Imul _ _ (Iint _)
        (Finset.sum_induction _ (fun q : ℚ => Odd q.den) Iadd (by simp) ?_))
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2.1
      rcases hpp.eq_two_or_odd with rfl | hodd
      · exact L _ 1 1 odd_one (by norm_num)
      · exact L _ p 2 (Nat.odd_iff.mpr hodd) (by
          rw [mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hpp.ne_zero)]
          norm_num)
    · obtain ⟨k, rfl⟩ := ho
      rw [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
      simp
  have hP : ∀ j : ℕ, j * (j + 1) ≤ 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j <;> norm_num
      · rw [pow_succ]
        nlinarith [Nat.mul_le_mul_right (j + 1) h]
  have K : ∀ j : ℕ, 1 ≤ j → Odd ((2 : ℚ) ^ (j + 1) / ((j : ℚ) * ((j : ℚ) + 1))).den := by
    intro j hj
    obtain ⟨k, o, ho, hjo⟩ := Nat.exists_eq_two_pow_mul_odd (n := j * (j + 1))
      (Nat.mul_ne_zero (by omega) (by omega))
    have hk : k ≤ j + 1 := by
      have h1 : 2 ^ k ≤ 2 ^ (j + 1) :=
        le_trans (by rw [hjo]; exact Nat.le_mul_of_pos_right _ ho.pos) (hP j)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    have ho0 : (o : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ho.pos.ne'
    have hq : (j : ℚ) * ((j : ℚ) + 1) = 2 ^ k * (o : ℚ) := by exact_mod_cast hjo
    apply L _ o (2 ^ r) ho
    rw [hq, hr, pow_add, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero (pow_ne_zero k two_ne_zero) ho0)]
    push_cast
    ring
  have G : ∀ e : ℕ, ∃ y : ℚ, Odd y.den ∧ 2 * bernoulli (2 * 2 ^ e) - 1 = 2 ^ e * y := by
    intro e
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * 2 ^ e := ⟨_, rfl⟩
    rw [← hm]
    have hmpos : 0 < m := by rw [hm]; positivity
    have hmq : (m : ℚ) = 2 * 2 ^ e := by exact_mod_cast hm
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℚ, ∀ i, Y i = 2 * bernoulli i *
        ((m - 1).choose (m - i - 1) : ℚ) *
        ((2 : ℚ) ^ (m - i + 1) / (((m - i : ℕ) : ℚ) * (((m - i : ℕ) : ℚ) + 1))) :=
      ⟨fun i => _, fun i => rfl⟩
    have hY1 : ∀ i, i < m → Odd (Y i).den := by
      intro i hi
      rw [hY]
      exact Imul _ _ (Imul _ _ (H1 i) (Inat _)) (K _ (by omega))
    have hY2 : ∀ i ∈ Finset.range m,
        bernoulli i * ((m + 1).choose i : ℚ) * (2 : ℚ) ^ (m + 1 - i) / ((m : ℚ) + 1) =
          2 ^ e * Y i := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨j, hj, hj1⟩ : ∃ j, m = i + j ∧ 1 ≤ j := ⟨m - i, by omega, by omega⟩
      rw [hY, show m - i = j by omega, show m + 1 - i = j + 1 by omega]
      have n1 := Nat.choose_mul_succ_eq m i
      rw [show m + 1 - i = j + 1 by omega] at n1
      have n2 := Nat.choose_symm (show j ≤ m by omega)
      rw [show m - j = i by omega] at n2
      rw [n2] at n1
      have n3 := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
      rw [Nat.sub_add_cancel hmpos, Nat.sub_add_cancel hj1] at n3
      have q1 : ((m + 1).choose i : ℚ) * ((j : ℚ) + 1) = (m.choose j : ℚ) * ((m : ℚ) + 1) := by
        exact_mod_cast n1.symm
      have q3 : (m : ℚ) * ((m - 1).choose (j - 1) : ℚ) = (m.choose j : ℚ) * (j : ℚ) := by
        exact_mod_cast n3
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj1q : (j : ℚ) + 1 ≠ 0 := by positivity
      have q4 : ((m + 1).choose i : ℚ) = ((m : ℚ) + 1) * (2 * 2 ^ e) *
          ((m - 1).choose (j - 1) : ℚ) / ((j : ℚ) * ((j : ℚ) + 1)) := by
        rw [eq_div_iff (mul_ne_zero hj0 hj1q)]
        linear_combination (j : ℚ) * q1 - ((m : ℚ) + 1) * q3 +
          (((m : ℚ) + 1) * ((m - 1).choose (j - 1) : ℚ)) * hmq
      rw [q4, div_eq_iff hm1]
      ring
    have hL : ∑ k ∈ Finset.range 2, (k : ℚ) ^ m = 1 := by
      simp [Finset.sum_range_succ, hmpos.ne']
    have F := sum_range_pow 2 m
    rw [hL, Finset.sum_range_succ] at F
    simp only [Nat.cast_ofNat] at F
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one] at F
    have hlast : bernoulli m * ((m + 1 : ℕ) : ℚ) * 2 / ((m : ℚ) + 1) = 2 * bernoulli m := by
      push_cast
      rw [div_eq_iff hm1]
      ring
    rw [hlast, Finset.sum_congr rfl hY2, ← Finset.mul_sum] at F
    refine ⟨-∑ i ∈ Finset.range m, Y i, ?_, by linear_combination (-1 : ℚ) * F⟩
    rw [Rat.den_neg_eq_den]
    exact Finset.sum_induction Y (fun q : ℚ => Odd q.den) Iadd (by simp)
      (fun i hi => hY1 i (Finset.mem_range.mp hi))
  have hS : (Finset.range (2 * 2 ^ 33 + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * 2 ^ 33) =
      ({2, 3, 5, 17, 257, 65537} : Finset ℕ) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hp, hd⟩
      rw [show 2 * 2 ^ 33 = 2 ^ 34 by norm_num] at hd
      obtain ⟨e, he, hqe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have hq : q = 2 ^ e + 1 := by
        have := hp.pos
        omega
      subst hq
      revert hp
      interval_cases e <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by norm_num, by norm_num, Nat.dvd_of_mod_eq_zero (by norm_num)⟩
  have hsum : ∑ p ∈ ({2, 3, 5, 17, 257, 65537} : Finset ℕ), (1 : ℚ) / p =
      9415110953 / 8589934590 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton]
    · norm_num
    all_goals decide
  intro h
  obtain ⟨x, _, hx, -, -⟩ := h 33 (by norm_num)
  have hx' : ((bernoulli (2 * 2 ^ 33)).num : ℚ) + 1 = -8589934592 * x := by
    have e : (OMA.S_oeis_a081739_c2.N 33 : ℚ) = ((bernoulli (2 * 2 ^ 33)).num : ℚ) := by
      rw [OMA.S_oeis_a081739_c2.N, pow_succ']
    rw [OMA.S_oeis_a081739_c2.a, e] at hx
    linear_combination (-8589934592 : ℚ) * hx
  have hN : (bernoulli (2 * 2 ^ 33)).num + 1 = -8589934592 * x := by exact_mod_cast hx'
  obtain ⟨y, hyodd, hG⟩ := G 33
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen (2 ^ 33)
  rw [hS, hsum] at hz
  generalize bernoulli (2 * 2 ^ 33) = B at hz hG hN
  have hBl : B = z - 9415110953 / 8589934590 := by linarith
  have hcop : Nat.Coprime (z * 8589934590 - 9415110953).natAbs (8589934590 : ℤ).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨3314910613, 3633351441 - 3314910613 * z, by ring⟩
  have hnum : B.num = z * 8589934590 - 9415110953 := by
    have hB : B = ((z * 8589934590 - 9415110953 : ℤ) : ℚ) / ((8589934590 : ℤ) : ℚ) := by
      push_cast
      linarith
    rw [hB]
    exact Rat.num_div_eq_of_coprime (by norm_num) hcop
  obtain ⟨c, hc⟩ := hyodd
  have hy := Rat.mul_den_eq_num y
  rw [hc] at hy
  push_cast at hy
  have hQ : (2 * ((z : ℚ) * 8589934590 - 9415110953) - 8589934590) * (2 * (c : ℚ) + 1) =
      8589934592 * (y.num : ℚ) * 8589934590 := by
    linear_combination (8589934592 * 8589934590 : ℚ) * hy +
      (8589934590 * (2 * (c : ℚ) + 1)) * hG - (2 * 8589934590 * (2 * (c : ℚ) + 1)) * hBl
  have hI : (2 * (z * 8589934590 - 9415110953) - 8589934590) * (2 * (c : ℤ) + 1) =
      8589934592 * y.num * 8589934590 := by exact_mod_cast hQ
  have hM : z * 8589934590 - 9415110953 = -8589934592 * x - 1 := by linarith
  have hkey : 8589934592 * ((4 * (x * (c : ℤ)) + 2 * x + 2 * c + 1) + y.num * 8589934590) = 0 := by
    linear_combination (-1 : ℤ) * hI + (2 * (2 * (c : ℤ) + 1)) * hM
  omega
