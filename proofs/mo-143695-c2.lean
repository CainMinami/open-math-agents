import OMAStatements.S_mo_143695_c2

open Finset ArithmeticFunction OMA.S_mo_143695_c2

namespace DeficiencyProof

/- 固定 m 和 p 后，沿指数方向移动 b 步时，亏数满足仿射递推。
   全程在 ZMod d 中保留符号，不要求 d 与 p 互素。 -/
private def value (m p d a : ℕ) : ZMod d :=
  (deficiency (m * p ^ a) : ZMod d)

private theorem formula {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (d a : ℕ) :
    value m p d a = 2 * (m : ZMod d)^2 * (p : ZMod d)^(2*a) -
      (sigma 1 (m^2) : ZMod d) * ∑ i ∈ range (2*a+1), (p : ZMod d)^i := by
  unfold value deficiency
  rw [mul_pow m, ← pow_mul, Nat.mul_comm a 2,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 (2*a)),
    sigma_one_apply_prime_pow hp]
  push_cast
  rw [mul_pow, ← pow_mul, Nat.mul_comm a 2, mul_assoc]

private theorem shift {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (d a b : ℕ) :
    value m p d (a+b) =
      (p : ZMod d)^(2*b) * value m p d a -
      (sigma 1 (m^2) : ZMod d) * ∑ i ∈ range (2*b), (p : ZMod d)^i := by
  rw [formula hp hc, formula hp hc, show 2*(a+b)+1 = 2*b+(2*a+1) by omega,
      sum_range_add, show 2*(a+b) = 2*b+2*a by omega, pow_add]
  simp_rw [pow_add]
  rw [← mul_sum]
  ring

private theorem cancel_gcd {d : ℕ} (hd : 0 < d) (s x : ℕ) :
    d ∣ s*x ↔ d / d.gcd s ∣ x := by
  constructor
  · intro h
    have hh : s*x ≡ s*0 [MOD d] := by simpa [Nat.modEq_zero_iff_dvd] using h
    exact Nat.modEq_zero_iff_dvd.mp (hh.cancel_left_div_gcd hd)
  · intro h
    have hh := Nat.mul_dvd_mul (Nat.gcd_dvd_right d s) h
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d s)] at hh

private theorem geom_order {p : ℕ} (hp : p.Prime) (c b : ℕ) :
    c ∣ ∑ i ∈ range (2*b), p^i ↔
      orderOf ((p : ZMod (c * (p-1))) ^ 2) ∣ b := by
  have h : (∑ i ∈ range (2*b), p^i) * (p-1) + 1 = p^(2*b) := by
    simpa only [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p-1) (2*b)
  let M := c * (p-1)
  have he : ((p : ZMod M)^2)^b = 1 ↔ p^(2*b) ≡ 1 [MOD M] := by
    simpa only [Nat.cast_pow, Nat.cast_one, pow_mul] using
      ZMod.natCast_eq_natCast_iff (p^(2*b)) 1 M
  have aux (x : ℕ) : (x+1 ≡ 1 [MOD M]) ↔ x ≡ 0 [MOD M] := by
    constructor
    · intro hx
      apply Nat.ModEq.add_right_cancel' 1
      simpa using hx
    · intro hx
      simpa using hx.add_right 1
  rw [orderOf_dvd_iff_pow_eq_one, he, ← h, aux, Nat.modEq_zero_iff_dvd]
  exact (Nat.mul_dvd_mul_iff_right (show 0 < p-1 by have := hp.two_le; omega)).symm

private theorem returns {m p d r : ℕ} (hp : p.Prime) (hc : m.Coprime p) (hd : 0 < d)
    (hr : value m p d r = 0) (b : ℕ) :
    value m p d (r+b) = 0 ↔ stride m p d ∣ b := by
  rw [shift hp hc, hr, mul_zero, zero_sub, neg_eq_zero]
  have h := (ZMod.natCast_eq_zero_iff
    (sigma 1 (m^2) * ∑ i ∈ range (2*b), p^i) d)
  rw [cancel_gcd hd, geom_order hp] at h
  push_cast at h
  exact h

/- 首次命中零之前（含零）不能有两个相同的余数，否则可删去中间一段。 -/
private theorem first_bound {m p d r : ℕ} (hp : p.Prime) (hc : m.Coprime p) (hd : 0 < d)
    (hr : value m p d r = 0) (hmin : ∀ i, value m p d i = 0 → r ≤ i) : r < d := by
  have : NeZero d := ⟨hd.ne'⟩
  have aux (i j : ℕ) (hi : i < j) (hj : j ≤ r)
      (he : value m p d i = value m p d j) : False := by
    have h : value m p d (i + (r-j)) = 0 := by
      rw [shift hp hc, he, ← shift hp hc, Nat.add_sub_of_le hj, hr]
    have := hmin _ h
    omega
  have inj : Function.Injective (fun i : Fin (r+1) => value m p d i.val) := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (aux _ _ h (Nat.le_of_lt_succ j.isLt) he).elim
    · exact h
    · exact (aux _ _ h (Nat.le_of_lt_succ i.isLt) he.symm).elim
  apply Nat.lt_of_succ_le
  simpa only [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective _ inj

private theorem classification (m p d : ℕ) (hp : p.Prime) (hc : m.Coprime p) (hd : 0 < d) :
    (∀ a : ℕ, ¬ (d : ℤ) ∣ deficiency (m * p ^ a)) ∨
      ∃ r : ℕ, r < d ∧ ∀ a : ℕ, (d : ℤ) ∣ deficiency (m * p ^ a) ↔
        ∃ k : ℕ, a = r + stride m p d * k := by
  classical
  have test (a : ℕ) : (d : ℤ) ∣ deficiency (m*p^a) ↔ value m p d a = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).symm
  simp_rw [test]
  by_cases h : ∃ a, value m p d a = 0
  · let r := Nat.find h
    have hr : value m p d r = 0 := Nat.find_spec h
    have hmin : ∀ i, value m p d i = 0 → r ≤ i := fun _ => Nat.find_min' h
    refine Or.inr ⟨r, first_bound hp hc hd hr hmin, ?_⟩
    intro a
    constructor
    · intro ha
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (hmin a ha)
      obtain ⟨k, hk⟩ := (returns hp hc hd hr b).mp ha
      exact ⟨k, by rw [hk]⟩
    · rintro ⟨k, rfl⟩
      exact (returns hp hc hd hr _).mpr (dvd_mul_right _ _)
  · exact Or.inl (not_exists.mp h)

/- 用素因数分解把平方的约数和写成奇数项几何和的乘积。 -/
private theorem sigma_square {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (sigma 1 (n^2) : ZMod d) =
      ∏ q ∈ n.primeFactors, ∑ i ∈ range (2 * n.factorization q + 1), (q : ZMod d)^i := by
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero 2 hn),
    Nat.primeFactors_pow n (by decide : 2 ≠ 0), Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]

private theorem geom_zero {p : ℕ} (hp : p.Prime) (q t : ℕ) :
    (∑ i ∈ range t, (q : ZMod p)^i) = 0 ↔
      (if (q : ZMod p) = 1 then p else orderOf (q : ZMod p)) ∣ t := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hq : (q : ZMod p) = 1
  · rw [if_pos hq, hq]
    simp [ZMod.natCast_eq_zero_iff]
  · rw [if_neg hq, orderOf_dvd_iff_pow_eq_one]
    have hz := geom_sum_mul (q : ZMod p) t
    rw [← sub_eq_zero (a := (q : ZMod p)^t) (b := 1), ← hz, mul_eq_zero,
      or_iff_left (sub_ne_zero.mpr hq)]

private theorem common {n p : ℕ} (h : p ∈ n.primeFactors) :
    (p : ℤ) ∣ deficiency n ↔
      ∃ q ∈ n.primeFactors,
        (if (q : ZMod p) = 1 then p else orderOf (q : ZMod p)) ∣
          2 * n.factorization q + 1 := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp h
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, deficiency]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hd, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_sub, neg_eq_zero, sigma_square hn, prod_eq_zero_iff]
  simp_rw [geom_zero hp]

private theorem two_excluded {n : ℕ} (hn : n ≠ 0) : ¬ (2 : ℤ) ∣ deficiency n := by
  have hs : (sigma 1 (n^2) : ZMod 2) = 1 := by
    rw [sigma_square hn]
    apply prod_eq_one
    intro q _
    rcases Nat.even_or_odd q with he|ho
    · rw [ZMod.natCast_eq_zero_iff_even.mpr he, geom_sum_succ, zero_mul, zero_add]
    · rw [ZMod.natCast_eq_one_iff_odd.mpr ho]
      simp [show (2 : ZMod 2) = 0 by decide]
  change ¬ ((2 : ℕ) : ℤ) ∣ deficiency n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, deficiency]
  push_cast
  rw [hs, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_sub, neg_eq_zero]
  exact one_ne_zero

/- 对奇数 d，取两个模 d 余 1 的不同大素数。两个局部约数和
   分别模 d 余 2 和 1，而 n 的平方模 d 余 1。 -/
private theorem realize (d : ℕ) (hd : 0 < d) (ho : Odd d) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ 2 ≤ n.primeFactors.card ∧
      n.Coprime d ∧ (d : ℤ) ∣ deficiency n := by
  obtain ⟨k, hk⟩ := ho
  let a := k + 1
  have ha : a ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨p, hp, hpl, hp1⟩ := Nat.exists_prime_gt_modEq_one (B+d+2) hd.ne'
  obtain ⟨q, hq, hql, hq1⟩ := Nat.exists_prime_gt_modEq_one p hd.ne'
  have hp2 : Odd p := hp.odd_of_ne_two (by omega)
  have hq2 : Odd q := hq.odd_of_ne_two (by omega)
  have hpa := Nat.le_self_pow ha p
  have hqd := Nat.le_self_pow hd.ne' q
  have hbig := Nat.le_mul_of_pos_right (p^a) (pow_pos hq.pos d)
  refine ⟨p^a * q^d, by omega, hp2.pow.mul hq2.pow, by omega,
    Nat.not_prime_mul (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Nat.primeFactors_prime_pow ha hp, Nat.primeFactors_prime_pow hd.ne' hq]
    simp [hql.ne]
  · exact ((Nat.coprime_of_lt_prime hd.ne' (by omega : d < p) hp).pow_left a).mul_left
      ((Nat.coprime_of_lt_prime hd.ne' (by omega : d < q) hq).pow_left d)
  · have P : (p : ZMod d) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 d).mpr hp1
    have Q : (q : ZMod d) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff q 1 d).mpr hq1
    have hlen : 2*a+1 = d+2 := by unfold a; omega
    have hcop := Nat.coprime_pow_primes (2*a) (2*d) hp hq hql.ne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, deficiency, mul_pow (p^a),
        ← pow_mul, ← pow_mul, Nat.mul_comm a 2, Nat.mul_comm d 2,
        isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq, hlen]
    push_cast
    simp [P, Q]

private theorem spectrum (d : ℕ) (hd : 0 < d) :
    (∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ (d : ℤ) ∣ deficiency n) ↔ Odd d := by
  constructor
  · rintro ⟨n, hn, _, hdvd⟩
    apply Nat.not_even_iff_odd.mp
    intro he
    have h2 : 2 ∣ d := even_iff_two_dvd.mp he
    exact two_excluded (by omega : n ≠ 0) (dvd_trans (by exact_mod_cast h2) hdvd)
  · intro ho
    obtain ⟨n, _, _, hn, hnp, _, _, hdvd⟩ := realize d hd ho 0
    exact ⟨n, hn, hnp, hdvd⟩

end DeficiencyProof

open DeficiencyProof

theorem OMA.solution : type_of% @OMA.S_mo_143695_c2.main := by
  exact ⟨fun m p d _ => classification m p d, fun _ _ _ _ h => common h,
    fun d hd => ⟨spectrum d hd, realize d hd⟩⟩
