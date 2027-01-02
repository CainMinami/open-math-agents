import OMAStatements.S_mo_248097_c2

open OMA.S_mo_248097_c2 Polynomial Finset

namespace LegendreJet

private noncomputable def hasse (q : ℕ) : ℤ[X] :=
  ((X * (X - 1) * (X - C (X : ℤ[X]))) ^ ((q - 1) / 2)).coeff (q - 1)

/- 对 x 取中间系数。两个线性因子各贡献一个二项式系数。 -/
private lemma middle {R : Type} [CommRing R] (t : R) (n : ℕ) :
    ((X * (X - 1) * (X - C t)) ^ n).coeff (n + n) =
      ∑ i ∈ range (n + 1), (-1 : R) ^ n * (n.choose i : R) ^ 2 * t ^ i := by
  rw [mul_assoc, mul_pow, coeff_X_pow_mul, mul_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hin := mem_range_succ_iff.mp hi
  change ((X - 1 : R[X]) ^ n).coeff i * ((X - C t) ^ n).coeff (n - i) = _
  rw [show (X - 1 : R[X]) = X + C (-1) by simp [sub_eq_add_neg],
    show X - C t = X + C (-t) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self hin, Nat.choose_symm hin,
    neg_eq_neg_one_mul t, mul_pow]
  rw [show (-1 : R) ^ n = (-1) ^ (n - i) * (-1) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hin]]
  ring

private lemma hasse_formula {q : ℕ} (hq : Odd q) :
    hasse q = ∑ i ∈ range ((q - 1) / 2 + 1),
      C ((-1 : ℤ) ^ ((q - 1) / 2) * (((q - 1) / 2).choose i : ℤ) ^ 2) * X ^ i := by
  let n := (q - 1) / 2
  have h : q - 1 = n + n := by
    have := Nat.odd_iff.mp hq
    dsimp [n]
    omega
  change ((X * (X - 1) * (X - C (X : ℤ[X]))) ^ n).coeff (q - 1) =
    ∑ i ∈ range (n + 1), C ((-1 : ℤ) ^ n * (n.choose i : ℤ) ^ 2) * X ^ i
  rw [h, middle]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

private lemma hasse_coeff {q : ℕ} (hq : Odd q) {m : ℕ} (hm : m ≤ (q - 1) / 2) :
    (hasse q).coeff m = (-1 : ℤ) ^ ((q - 1) / 2) * (((q - 1) / 2).choose m : ℤ) ^ 2 := by
  rw [hasse_formula hq, finsetSum_coeff, sum_eq_single_of_mem m (mem_range_succ_iff.mpr hm)]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hi)]

/- 模 q 的 (q-1)/2 等于 -1/2。只需对 m < p 的阶乘取逆。 -/
private lemma choose_square {p k m : ℕ} [hp : Fact p.Prime] (ho : Odd p)
    (hk : 0 < k) (hm : m ≤ (p - 1) / 2) :
    (((p ^ k - 1) / 2).choose m : ZMod (p ^ k)) ^ 2 =
      ((∏ i ∈ range m, ((2 : ZMod (p ^ k))⁻¹ + i)) *
        (m.factorial : ZMod (p ^ k))⁻¹) ^ 2 := by
  let n := (p ^ k - 1) / 2
  have hp2 := hp.out.two_le
  have hop := Nat.odd_iff.mp ho
  have hmn : m ≤ n := by
    have := Nat.le_self_pow hk.ne' p
    dsimp [n]
    omega
  have h2 : IsUnit (2 : ZMod (p ^ k)) := by
    rw [← Nat.cast_two, ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hk]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hf : IsUnit (m.factorial : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hk, hp.out.dvd_factorial]
    omega
  have hn : (n : ZMod (p ^ k)) = -(2 : ZMod (p ^ k))⁻¹ := by
    have hh : 2 * n + 1 = p ^ k := by
      have := Nat.odd_iff.mp (show Odd (p ^ k) from ho.pow)
      dsimp [n]
      omega
    have hh' : (2 : ZMod (p ^ k)) * n + 1 = 0 := by
      rw [← Nat.cast_two, ← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add, hh,
        ZMod.natCast_self]
    apply h2.mul_left_cancel
    rw [mul_neg, ZMod.mul_inv_of_unit _ h2]
    exact eq_neg_of_add_eq_zero_left hh'
  have hc : (n.choose m : ZMod (p ^ k)) =
      (∏ i ∈ range m, ((n - i : ℕ) : ZMod (p ^ k))) * (m.factorial : ZMod (p ^ k))⁻¹ := by
    rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm,
      ← mul_assoc, ZMod.inv_mul_of_unit _ hf, one_mul]
  have hprod : (∏ i ∈ range m, ((n - i : ℕ) : ZMod (p ^ k))) =
      ∏ i ∈ range m, (-1 : ZMod (p ^ k)) * ((2 : ZMod (p ^ k))⁻¹ + i) := by
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans hmn), hn]
    ring
  rw [hc, hprod, prod_mul_distrib, prod_const, card_range, mul_pow, mul_pow, ← pow_mul,
    mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, mul_pow]

private lemma atLevel {p : ℕ} [Fact p.Prime] (ho : Odd p)
    {k : ℕ} (hk : 0 < k) (lam : ZMod (p ^ k)) :
    (∑ m ∈ range ((p - 1) / 2 + 1), ((hasse (p ^ k)).coeff m : ZMod (p ^ k)) * lam ^ m) =
      (-1) ^ ((p ^ k - 1) / 2) * truncF p lam := by
  rw [truncF, Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range_succ_iff.mp hm
  have hq := Nat.le_self_pow hk.ne' p
  rw [hasse_coeff ho.pow (by omega), Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_pow, Int.cast_natCast, choose_square ho hk hm', mul_assoc]

/- 次数小于 2(p-1) 时，有限域求和仅留下 x^(p-1) 项。 -/
private lemma moment {p : ℕ} [hp : Fact p.Prime] (j : ℕ) (hj : j < 2 * (p - 1)) :
    (∑ x : ZMod p, x ^ j) = if j = p - 1 then -1 else 0 := by
  have hp2 := hp.out.two_le
  rcases lt_trichotomy j (p - 1) with h | rfl' | h
  · rw [if_neg h.ne]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; exact h)
  · rw [rfl', if_pos rfl]
    have hx (x : ZMod p) : x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
      by_cases h : x = 0
      · simp [h, zero_pow (show p - 1 ≠ 0 by omega)]
      · rw [ZMod.pow_card_sub_one_eq_one h, if_neg h, sub_zero]
    simp [hx, sum_sub_distrib, ZMod.card]
  · rw [if_neg h.ne']
    have hx (x : ZMod p) : x ^ j = x ^ (j - (p - 1)) := by
      calc
        x ^ j = x ^ (j - p) * x ^ p := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = x ^ (j - (p - 1)) := by rw [ZMod.pow_card, ← pow_succ]; congr 1; omega
    simp_rw [hx]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

private lemma sum_eval {p : ℕ} [hp : Fact p.Prime] (P : (ZMod p)[X])
    (h : P.natDegree < 2 * (p - 1)) :
    -(∑ x : ZMod p, P.eval x) = P.coeff (p - 1) := by
  simp_rw [eval_eq_sum_range' h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hp2 := hp.out.two_le
  rw [sum_eq_single_of_mem (p - 1) (mem_range.mpr (by omega))]
  · rw [moment _ (by omega), if_pos rfl, mul_neg, mul_one, neg_neg]
  · intro j hj hne
    rw [moment _ (mem_range.mp hj), if_neg hne, mul_zero]

private lemma fibre {p : ℕ} [Fact p.Prime] (ho : Odd p) (a : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = a).card : ZMod p) =
      a ^ ((p - 1) / 2) + 1 := by
  have hp := Nat.odd_iff.mp ho
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have he : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) =
      {y : ZMod p | y ^ 2 = a}.toFinset := by ext; simp
  rw [he, ← Int.cast_natCast, quadraticChar_card_sqrts hchar, Int.cast_add, Int.cast_one,
    quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card, show p / 2 = (p - 1) / 2 by omega]

private lemma point_trace {p : ℕ} [hp : Fact p.Prime] (ho : Odd p) (lam : ZMod p) :
    (traceA p lam : ZMod p) = (hasse p).eval₂ (Int.castRingHom (ZMod p)) lam := by
  let P := X * (X - 1) * (X - C lam)
  let n := (p - 1) / 2
  have hP : P.natDegree ≤ 3 := by
    dsimp [P]
    compute_degree!
  have hd : (P ^ n).natDegree < 2 * (p - 1) := by
    refine lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hP)) ?_
    have := hp.out.two_le
    dsimp [n]
    omega
  calc
    (traceA p lam : ZMod p) = -(∑ x : ZMod p, (P ^ n).eval x) := by
      simp only [traceA, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Int.cast_sum, fibre ho, Finset.sum_add_distrib, Finset.sum_const, card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, P, n, eval_pow, eval_mul, eval_sub, eval_one,
        eval_C, eval_X]
      ring
    _ = (P ^ n).coeff (p - 1) := sum_eval _ hd
    _ = (hasse p).eval₂ (Int.castRingHom (ZMod p)) lam := by
      let e := eval₂RingHom (Int.castRingHom (ZMod p)) lam
      change _ = e (hasse p)
      rw [hasse, ← coeff_map]
      simp [P, n, e]

private lemma firstLevel {p : ℕ} [Fact p.Prime] (ho : Odd p) (lam : ZMod p) :
    (hasse p).eval₂ (Int.castRingHom (ZMod p)) lam =
      (-1) ^ ((p - 1) / 2) * truncF p lam := by
  have h := @atLevel p _ ho 1 (by decide)
  rw [pow_one] at h
  rw [← h lam, hasse_formula ho, eval₂_finsetSum]
  apply sum_congr rfl
  intro m hm
  rw [← hasse_formula ho, hasse_coeff ho (mem_range_succ_iff.mp hm)]
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
  rfl

/- 先对 y 取系数，把平面曲线的矩阵项化为三次多项式的中间系数。 -/
private lemma y_coeff {R : Type} [CommRing R] (f : R) {d : ℕ} (hd : 2 * (d / 2) = d) :
    ((X ^ 2 - C f) ^ d).coeff d =
      ((d.choose (d / 2) : R) * (-1) ^ (d / 2)) * f ^ (d / 2) := by
  have he : (X ^ 2 - C f) ^ d = expand R 2 ((X + C (-f)) ^ d) := by
    rw [map_pow, map_add, expand_X, expand_C, map_neg, sub_eq_add_neg]
  rw [he, coeff_expand (by decide : 0 < 2), if_pos (show 2 ∣ d from ⟨d / 2, hd.symm⟩),
    coeff_X_add_C_pow, show d - d / 2 = d / 2 by omega,
    neg_eq_neg_one_mul f, mul_pow]
  ring

private lemma matrix_formula {q : ℕ} (ho : Odd q) :
    higherHW q = C (((q - 1).choose ((q - 1) / 2) : ℤ) * (-1) ^ ((q - 1) / 2)) *
      hasse q := by
  have hd : 2 * ((q - 1) / 2) = q - 1 := by have := Nat.odd_iff.mp ho; omega
  rw [higherHW, y_coeff _ hd]
  let a := (q - 1).choose ((q - 1) / 2)
  have he : (a : (ℤ[X])[X]) * (-1) ^ ((q - 1) / 2) =
      C (C ((a : ℤ) * (-1) ^ ((q - 1) / 2))) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [he, coeff_C_mul]
  rfl

/- Pascal 递推给出归一化因子模 p 的值，从而它在每一层均可逆。 -/
private lemma binom_mod {p : ℕ} [hp : Fact p.Prime] (k i : ℕ) (hi : i < p ^ k) :
    ((p ^ k - 1).choose i : ZMod p) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : ((p ^ k).choose (i + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_pow (by omega) hi.ne)
    have h : (p ^ k).choose (i + 1) =
        (p ^ k - 1).choose i + (p ^ k - 1).choose (i + 1) := by
      rw [← Nat.choose_succ_succ', Nat.sub_add_cancel (by omega)]
    rw [h, Nat.cast_add, ih (by omega)] at hz
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hz

private lemma matrix_level {p : ℕ} [Fact p.Prime] (ho : Odd p)
    {k : ℕ} (hk : 0 < k) (lam : ZMod (p ^ k)) :
    (∑ m ∈ range ((p - 1) / 2 + 1), ((higherHW (p ^ k)).coeff m : ZMod (p ^ k)) * lam ^ m) =
      ((p ^ k - 1).choose ((p ^ k - 1) / 2) : ZMod (p ^ k)) * truncF p lam := by
  simp only [matrix_formula ho.pow, coeff_C_mul, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc, ← Finset.mul_sum]
  rw [atLevel ho hk, ← mul_assoc ((-1 : ZMod (p ^ k)) ^ _), ← sq, ← pow_mul,
    mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma matrix_trace {p : ℕ} [Fact p.Prime] (ho : Odd p) (lam : ZMod p) :
    (traceA p lam : ZMod p) = (higherHW p).eval₂ (Int.castRingHom (ZMod p)) lam := by
  have h := binom_mod (p := p) 1
  rw [pow_one] at h
  have hp := Nat.odd_iff.mp ho
  rw [point_trace ho, matrix_formula ho, eval₂_mul, eval₂_C,
    map_mul, map_natCast, map_pow, map_neg, map_one,
    h _ (by omega), ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

end LegendreJet

open LegendreJet

theorem OMA.solution : type_of% @OMA.S_mo_248097_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp ho k hk
    refine ⟨?_, matrix_level ho hk⟩
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hk, ← ZMod.natCast_eq_zero_iff]
    have hq : 0 < p ^ k := pow_pos hp.out.pos _
    rw [binom_mod k _ (by omega)]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · intro p hp ho lam
    exact ⟨matrix_trace ho lam, (point_trace ho lam).trans (firstLevel ho lam)⟩
  · decide +kernel
