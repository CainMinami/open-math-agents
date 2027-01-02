import OMAStatements.S_oeis_a096126_c2

/-!
沿用 A096126 / A096127 已知证明的 Legendre 公式和数位和方法。
参见 https://www.trureturing.org/research/oeis-a096127-factorial-square-divisibility-prime-power/
这里保留每个素数处的估计，用于判定 A057599 的素因子，再联系两个极值。
-/

namespace OMA.S_oeis_a096126_c2

variable {p n : ℕ}

private lemma legendre (hp : p.Prime) (a : ℕ) :
    (p - 1) * a.factorial.factorization p + (p.digits a).sum = a := by
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p a)]

private lemma digitSum_add_le (hp : p.Prime) (a b : ℕ) :
    (p.digits (a + b)).sum ≤ (p.digits a).sum + (p.digits b).sum := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero) (a + b).factorial_ne_zero).2
    (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  rw [Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero, Finsupp.add_apply] at h
  have h' := Nat.mul_le_mul_left (p - 1) h
  rw [mul_add] at h'
  have ha := legendre hp a
  have hb := legendre hp b
  have hab := legendre hp (a + b)
  omega

private lemma digitSum_shift (hp : p.Prime) (a : ℕ) :
    (p.digits (p * a)).sum = (p.digits a).sum := by
  by_cases h : a = 0
  · simp [h]
  rw [Nat.digits_base_mul hp.one_lt (Nat.pos_of_ne_zero h), List.sum_cons, zero_add]

private lemma digitSum_mul_le (hp : p.Prime) (a b : ℕ) :
    (p.digits (a * b)).sum ≤ (p.digits a).sum * (p.digits b).sum := by
  have repeat_add (d : ℕ) : (p.digits (a * d)).sum ≤ (p.digits a).sum * d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, Nat.mul_succ]
      exact (digitSum_add_le hp _ _).trans (Nat.add_le_add_right ih _)
  have expand (l : List ℕ) :
      (p.digits (a * Nat.ofDigits p l)).sum ≤ (p.digits a).sum * l.sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [Nat.ofDigits_cons, mul_add, mul_left_comm a p, List.sum_cons, mul_add]
      refine (digitSum_add_le hp _ _).trans (Nat.add_le_add (repeat_add d) ?_)
      rw [digitSum_shift hp]
      exact ih
  simpa only [Nat.ofDigits_digits] using expand (p.digits b)

private lemma value_zero (p : ℕ) (l : List ℕ) (h : l.sum = 0) :
    Nat.ofDigits p l = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons, ih (by omega), mul_zero, add_zero]
    omega

private lemma value_power (p : ℕ) (l : List ℕ) (h : l.sum = 1) :
    ∃ e : ℕ, p ^ e = Nat.ofDigits p l := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons]
    by_cases hd : d = 0
    · obtain ⟨e, he⟩ := ih (by omega)
      exact ⟨e + 1, by rw [pow_succ', he, hd, zero_add]⟩
    · exact ⟨0, by rw [pow_zero, value_zero p l (by omega), mul_zero, add_zero]; omega⟩

private lemma digitSum_pos (p : ℕ) (hn : 0 < n) : 0 < (p.digits n).sum := by
  by_contra! h
  have he := value_zero p (p.digits n) (Nat.eq_zero_of_le_zero h)
  rw [Nat.ofDigits_digits] at he
  exact hn.ne' he

private lemma digitSum_pow (hp : p.Prime) (e : ℕ) : (p.digits (p ^ e)).sum = 1 := by
  induction e with
  | zero => simp [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
  | succ e ih => rw [pow_succ', digitSum_shift hp, ih]

private lemma digitSum_one_iff (hn : 2 ≤ n) (hp : p.Prime) :
    (p.digits n).sum = 1 ↔ ∃ e : ℕ, 0 < e ∧ p ^ e = n := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := value_power p (p.digits n) h
    rw [Nat.ofDigits_digits] at he
    refine ⟨e, ?_, he⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at he
    omega
  · rintro ⟨e, _, rfl⟩
    exact digitSum_pow hp e

/- 记 s 为 n 的 p 进制数位和。等式两边均为 n²。 -/
private lemma valuation_balance (hp : p.Prime) (n : ℕ) :
    (p - 1) * ((n + (p.digits n).sum) * n.factorial.factorization p) +
        (p.digits n).sum ^ 2 =
      (p - 1) * (n ^ 2).factorial.factorization p + (p.digits (n ^ 2)).sum := by
  rw [legendre hp (n ^ 2)]
  have h := congrArg (fun x : ℕ => (n + (p.digits n).sum) * x) (legendre hp n)
  nlinarith only [h]

private lemma valuation_bound (hp : p.Prime) (n : ℕ) :
    (n + (p.digits n).sum) * n.factorial.factorization p ≤
      (n ^ 2).factorial.factorization p := by
  have h : (p.digits (n ^ 2)).sum ≤ (p.digits n).sum ^ 2 := by
    simpa only [pow_two] using digitSum_mul_le hp n n
  have he := valuation_balance hp n
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  omega

private lemma factorial_dvd {k : ℕ} (h : ∀ p : ℕ, p.Prime → k ≤ n + (p.digits n).sum) :
    n.factorial ^ k ∣ (n ^ 2).factorial := by
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ n.factorial_ne_zero)
    (n ^ 2).factorial_ne_zero).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (h p hp)).trans (valuation_bound hp n)

private lemma exact_quotient (hn : 2 ≤ n) :
    n.factorial ^ (n + 1) * partitions n = (n ^ 2).factorial := by
  apply Nat.mul_div_cancel'
  exact factorial_dvd fun p _ => Nat.add_le_add_left (digitSum_pos p (by omega : 0 < n)) n

/- 若 n 是 p 的幂，则估计取等。否则商至少含有 n! 的全部 p 因子。 -/
private lemma missing_prime (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ≤ n) :
    (¬ p ∣ partitions n) ↔ ∃ e : ℕ, 0 < e ∧ p ^ e = n := by
  have he := exact_quotient hn
  have hq : partitions n ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact (n ^ 2).factorial_ne_zero he.symm
  have hv := congrArg (fun m : ℕ => m.factorization p) he
  rw [Nat.factorization_mul (pow_ne_zero _ n.factorial_ne_zero) hq, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  rw [hp.dvd_iff_one_le_factorization hq]
  constructor
  · intro h
    apply (digitSum_one_iff hn hp).mp
    have hpos := digitSum_pos p (by omega : 0 < n)
    by_contra hne
    have hf := hp.factorization_pos_of_dvd n.factorial_ne_zero
      (Nat.dvd_factorial hp.pos hpn)
    have hle : (n + 2) * n.factorial.factorization p ≤
        (n ^ 2).factorial.factorization p :=
      (Nat.mul_le_mul_right _ (show n + 2 ≤ n + (p.digits n).sum by omega)).trans
        (valuation_bound hp n)
    rw [show n + 2 = (n + 1) + 1 by rfl, Nat.succ_mul] at hle
    omega
  · rintro ⟨e, _, hpow⟩
    have h₁ := digitSum_pow hp e
    have h₂ := digitSum_pow hp (e * 2)
    rw [hpow] at h₁
    rw [pow_mul, hpow] at h₂
    have h := valuation_balance hp n
    rw [h₁, h₂, one_pow] at h
    have heq := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.add_right_cancel h)
    omega

private lemma greatest_iff (hn : 2 ≤ n) :
    IsGreatest (exponents n) (n + 1) ↔ IsPrimePow n := by
  constructor
  · intro hg
    by_contra h
    have hd : n.factorial ^ (n + 2) ∣ (n ^ 2).factorial := by
      apply factorial_dvd
      intro p hp
      have hne : (p.digits n).sum ≠ 1 := by
        intro hs
        obtain ⟨e, he, heq⟩ := (digitSum_one_iff hn hp).mp hs
        exact h ((isPrimePow_nat_iff n).mpr ⟨p, e, hp, he, heq⟩)
      have hpos := digitSum_pos p (by omega : 0 < n)
      omega
    exact Nat.not_succ_le_self (n + 1) (hg.2 (show n + 2 ∈ exponents n from hd))
  · intro h
    obtain ⟨p, hpn, e, _, hp, he, hpow⟩ := (isPrimePow_nat_iff_bounded n).mp h
    have hmiss := (missing_prime hn hp hpn).mpr ⟨e, he, hpow⟩
    have hq := exact_quotient hn
    refine ⟨⟨partitions n, hq.symm⟩, ?_⟩
    intro k hk
    by_contra! hlt
    have hd : n.factorial ^ ((n + 1) + 1) ∣ (n ^ 2).factorial :=
      (pow_dvd_pow n.factorial hlt).trans hk
    rw [pow_succ, ← hq] at hd
    exact hmiss ((Nat.dvd_factorial hp.pos hpn).trans
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos n.factorial_pos _) hd))

/- 两个正整数商的顺序与指数的顺序恰好相反。 -/
private lemma least_iff_greatest (hn : 2 ≤ n) (k q : ℕ)
    (hq : n.factorial ^ k * q = (n ^ 2).factorial) :
    IsLeast (quotients n) q ↔ IsGreatest (exponents n) k := by
  have hpos : 0 < q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hq
    exact (n ^ 2).factorial_ne_zero hq.symm
  have hf : 1 < n.factorial := Nat.one_lt_factorial.mpr hn
  constructor
  · intro hmin
    refine ⟨⟨q, hq.symm⟩, ?_⟩
    rintro j ⟨r, hr⟩
    have hqr : q ≤ r := hmin.2 (show r ∈ quotients n from ⟨j, hr.symm⟩)
    apply (Nat.pow_le_pow_iff_right hf).mp
    apply Nat.le_of_mul_le_mul_right _ hpos
    exact (Nat.mul_le_mul_left _ hqr).trans (hr.symm.trans hq.symm).le
  · intro hmax
    refine ⟨⟨k, hq⟩, ?_⟩
    rintro r ⟨j, hr⟩
    have hj : j ≤ k := hmax.2 (show j ∈ exponents n from ⟨r, hr.symm⟩)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos n.factorial_pos j)
    exact (Nat.mul_le_mul_right q ((Nat.pow_le_pow_iff_right hf).mpr hj)).trans
      (hq.trans hr.symm).le

end OMA.S_oeis_a096126_c2

open OMA.S_oeis_a096126_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a096126_c2.main := by
  classical
  constructor
  · ext q
    simp [quotients]
  intro n hn
  have he := exact_quotient hn
  have hne : ∃ q, q ∈ quotients n := ⟨partitions n, n + 1, he⟩
  exact ⟨he, ⟨Nat.find hne, Nat.find_spec hne, fun _ h => Nat.find_min' hne h⟩,
    least_iff_greatest hn, (least_iff_greatest hn _ _ he).trans (greatest_iff hn),
    fun _ hp hpn => missing_prime hn hp hpn⟩
