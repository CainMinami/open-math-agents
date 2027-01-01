import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1

/-!
# Three prime factors including five or seven

Normalize the divisor sum of each prime power by the power itself.
The three factors give a uniform bound on the error term 1/m. Finite
geometric sums and their infinite limits then separate the possible
products from the interval forced by the equation.
-/

-- Credit: @Qwert-ly

open scoped ArithmeticFunction.sigma

namespace OMA.ThreePrimeBounds

private structure Exponent (a : ℕ) : Prop where
  two : 2 ≤ a
  even : Even a

private theorem Exponent.split2 {a : ℕ} (ha : Exponent a) : a = 2 ∨ 4 ≤ a := by
  have h := ha.two
  obtain ⟨k, hk⟩ := ha.even
  omega

private theorem Exponent.split4 {a : ℕ} (ha : Exponent a) (h : 4 ≤ a) :
    a = 4 ∨ 6 ≤ a := by
  obtain ⟨k, hk⟩ := ha.even
  omega

private theorem exponent_of_mem {m p : ℕ} (hs : IsSquare m) (h : p ∈ m.primeFactors) :
    Exponent (m.factorization p) := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.mp h
  have hpos := hp.factorization_pos_of_dvd hm hd
  obtain ⟨t, ht⟩ := hs
  have ht0 : t ≠ 0 := by
    intro hz
    exact hm (by rw [ht, hz, zero_mul])
  have he : m.factorization p = t.factorization p + t.factorization p := by
    rw [ht, Nat.factorization_mul ht0 ht0, Finsupp.add_apply]
  exact ⟨by omega, ⟨_, he⟩⟩

private def ratio (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | a + 1 => 1 + ratio p a / p

private theorem ratio2 (p : ℕ) :
    ratio p 2 = 1 + (1 + 1 / (p : ℚ)) / p := rfl

private theorem ratio4 (p : ℕ) :
    ratio p 4 = 1 + (1 + ratio p 2 / p) / p := rfl

private theorem ratio6 (p : ℕ) :
    ratio p 6 = 1 + (1 + ratio p 4 / p) / p := rfl

private def cap (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ratio_one (p a : ℕ) : 1 ≤ ratio p a := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [ratio]
    exact le_add_of_nonneg_right (div_nonneg (zero_le_one.trans ih) (Nat.cast_nonneg p))

private theorem ratio_nonneg (p a : ℕ) : 0 ≤ ratio p a :=
  zero_le_one.trans (ratio_one p a)

private theorem ratio_sigma {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (σ 1 (p ^ a) : ℚ) = ratio p a * (p : ℚ) ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  induction a with
  | zero => simp [ratio]
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_pow, ratio, pow_succ]
    field_simp; ring

private theorem lower {p a : ℕ} (x k : ℕ) (hp : 0 < p) (hx : p ≤ x) (hk : k ≤ a) :
    ratio x k ≤ ratio p a := by
  induction k generalizing a with
  | zero => exact ratio_one p a
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      have hi : ratio x k ≤ ratio p a := by
        apply ih
        exact Nat.le_of_succ_le_succ hk
      have hp' : (0 : ℚ) < p := by exact_mod_cast hp
      have hx' : (p : ℚ) ≤ x := by exact_mod_cast hx
      exact add_le_add_right (div_le_div₀ (ratio_nonneg p a) hi hp' hx') 1

private theorem at_base {p a : ℕ} (k : ℕ) (hk : k ≤ a) :
    ratio p k ≤ ratio p a := by
  have hstep : ∀ n, ratio p n ≤ ratio p (n + 1) := by
    intro n
    induction n with
    | zero => exact ratio_one p 1
    | succ n ih =>
      exact add_le_add_right (div_le_div_of_nonneg_right ih (Nat.cast_nonneg p)) 1
  exact monotone_nat_of_le_succ hstep hk

private theorem upper {p a : ℕ} (x : ℕ) (hx : 1 < x) (hxp : x ≤ p) :
    ratio p a ≤ cap x := by
  have hx1 : (1 : ℚ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℚ) < x := zero_lt_one.trans hx1
  have hsub : (0 : ℚ) < (x : ℚ) - 1 := sub_pos.mpr hx1
  have hcap : 0 ≤ cap x := div_nonneg hx0.le hsub.le
  have he : 1 + cap x / x = cap x := by
    unfold cap
    field_simp; ring
  induction a with
  | zero =>
    exact (le_add_of_nonneg_right (div_nonneg hcap hx0.le) : (1 : ℚ) ≤ 1 + cap x / x).trans_eq he
  | succ a ih =>
    have hxp' : (x : ℚ) ≤ p := by exact_mod_cast hxp
    exact (add_le_add_right (div_le_div₀ hcap ih hx0 hxp') 1).trans_eq he

private def Band (p q r a b c : ℕ) : Prop :=
  (4 : ℚ) - 1 / 44100 ≤ 3 * ratio p a * ratio q b * ratio r c ∧
  3 * ratio p a * ratio q b * ratio r c < 4

private theorem band_of_equation {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c)
    (he : 1 + 3 * σ 1 (p ^ a * q ^ b * r ^ c) = 4 * (p ^ a * q ^ b * r ^ c)) :
    Band p q r a b c := by
  have hcop : Nat.Coprime (p ^ a * q ^ b) (r ^ c) :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_pow_primes a c hp hr (hpq.trans hqr).ne,
       Nat.coprime_pow_primes b c hq hr hqr.ne⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (Nat.coprime_pow_primes a b hp hq hpq.ne)] at he
  have hm : 44100 ≤ p ^ a * q ^ b * r ^ c := by
    change 5 ^ 2 * 6 ^ 2 * 7 ^ 2 ≤ p ^ a * q ^ b * r ^ c
    exact Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.pow_le_pow_left h5 2).trans (Nat.pow_le_pow_right hp.pos ha.two))
      ((Nat.pow_le_pow_left (by omega : 6 ≤ q) 2).trans (Nat.pow_le_pow_right hq.pos hb.two)))
      ((Nat.pow_le_pow_left (by omega : 7 ≤ r) 2).trans (Nat.pow_le_pow_right hr.pos hc.two))
  have hm' : (44100 : ℚ) ≤ (p : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c := by
    exact_mod_cast hm
  have hm0 : (0 : ℚ) < (p : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c :=
    lt_of_lt_of_le (by norm_num) hm'
  have he' : (1 : ℚ) + 3 * ((σ 1 (p ^ a) : ℚ) * (σ 1 (q ^ b) : ℚ) * (σ 1 (r ^ c) : ℚ)) =
      4 * ((p : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ c) := by
    exact_mod_cast he
  rw [ratio_sigma hp, ratio_sigma hq, ratio_sigma hr] at he'
  constructor
  · apply le_of_mul_le_mul_right _ hm0
    linarith only [he', hm']
  · apply lt_of_mul_lt_mul_right _ hm0.le
    linarith only [he']

private theorem product_le {x y z X Y Z : ℚ} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) :
    3 * x * y * z ≤ 3 * X * Y * Z := by
  have hX := hx0.trans hx
  have hY := hy0.trans hy
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℚ) ≤ 3))
    hy hy0 (by positivity)) hz hz0 (by positivity)

private theorem large {p q r a b c x y z i j k : ℕ} (h : Band p q r a b c)
    (hx : ratio x i ≤ ratio p a) (hy : ratio y j ≤ ratio q b) (hz : ratio z k ≤ ratio r c)
    (test : 4 ≤ 3 * ratio x i * ratio y j * ratio z k) : False :=
  h.2.not_ge (test.trans (product_le hx hy hz
    (ratio_nonneg _ _) (ratio_nonneg _ _) (ratio_nonneg _ _)))

private theorem small {p q r a b c : ℕ} {x y z : ℚ} (h : Band p q r a b c)
    (hx : ratio p a ≤ x) (hy : ratio q b ≤ y) (hz : ratio r c ≤ z)
    (test : 3 * x * y * z < (4 : ℚ) - 1 / 44100) : False :=
  test.not_ge (h.1.trans (product_le hx hy hz
    (ratio_nonneg _ _) (ratio_nonneg _ _) (ratio_nonneg _ _)))

/-- Each open gap is certified by a small proper divisor for every interior integer. -/
private theorem gap {p : ℕ} (l u : ℕ) (hp : p.Prime)
    (cert : ∀ i : Fin (u - l - 1), ∃ d : Fin 17,
      2 ≤ d.val ∧ d.val < l + 1 + i.val ∧ d.val ∣ l + 1 + i.val) :
    p ≤ l ∨ u ≤ p := by
  by_contra! h
  let i : Fin (u - l - 1) := ⟨p - (l + 1), by omega⟩
  have hi : l + 1 + i.val = p := by dsimp [i]; omega
  obtain ⟨d, h2, hd, hdvd⟩ := cert i
  rw [hi] at hd hdvd
  exact (Nat.prime_def_lt'.mp hp).2 d.val h2 hd hdvd

/- For 5 and 17, the successive even exponents of 5 move the cutoff
   for the third prime from 83 to the interval from 227 to 251. -/

private theorem five17_two {r b c : ℕ} (hr : r.Prime) (h83 : 83 ≤ r)
    (hb : Exponent b) (hc : Exponent c) (h : Band 5 17 r 2 b c) : False := by
  rcases gap 83 89 hr (by decide +kernel) with hr83 | h89
  · rcases hb.split2 with rfl | hb4
    · exact small h le_rfl le_rfl (upper 83 (by decide) h83)
        (by norm_num [ratio2, cap])
    · exact large h le_rfl (at_base 4 hb4) (lower 83 2 hr.pos hr83 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h le_rfl (upper 17 (by decide) le_rfl) (upper 89 (by decide) h89)
      (by norm_num [ratio2, cap])

private theorem five17_four {r b c : ℕ} (hr : r.Prime) (h227 : 227 ≤ r)
    (hb : Exponent b) (hc : Exponent c) (h : Band 5 17 r 4 b c) : False := by
  rcases gap 233 239 hr (by decide +kernel) with hr233 | h239
  · rcases hb.split2 with rfl | hb4
    · exact small h le_rfl le_rfl (upper 227 (by decide) h227)
        (by norm_num [ratio2, ratio4, cap])
    · exact large h le_rfl (at_base 4 hb4) (lower 233 2 hr.pos hr233 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h le_rfl (upper 17 (by decide) le_rfl) (upper 239 (by decide) h239)
      (by norm_num [ratio2, ratio4, cap])

private theorem five17_six {r a b c : ℕ} (hr : r.Prime) (hr251 : r ≤ 251)
    (ha6 : 6 ≤ a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 17 r a b c) :
    False := by
  rcases gap 241 251 hr (by decide +kernel) with hr241 | h251
  · exact large h (at_base 6 ha6) (at_base 2 hb.two) (lower 241 2 hr.pos hr241 hc.two)
      (by norm_num [ratio2, ratio4, ratio6])
  · rcases hb.split2 with rfl | hb4
    · exact small h (upper 5 (by decide) le_rfl) le_rfl (upper 251 (by decide) h251)
        (by norm_num [ratio2, cap])
    · exact large h (at_base 6 ha6) (at_base 4 hb4) (lower 251 2 hr.pos hr251 hc.two)
        (by norm_num [ratio2, ratio4, ratio6])

private theorem five17 {r a b c : ℕ} (hr : r.Prime)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 17 r a b c) :
    False := by
  rcases gap 79 83 hr (by decide +kernel) with hr79 | h83
  · exact large h (at_base 2 ha.two) (at_base 2 hb.two) (lower 79 2 hr.pos hr79 hc.two)
      (by norm_num [ratio2])
  rcases gap 251 257 hr (by decide +kernel) with hr251 | h257
  · rcases ha.split2 with rfl | ha4
    · exact five17_two hr h83 hb hc h
    rcases gap 223 227 hr (by decide +kernel) with hr223 | h227
    · exact large h (at_base 4 ha4) (at_base 2 hb.two) (lower 223 2 hr.pos hr223 hc.two)
        (by norm_num [ratio2, ratio4])
    rcases ha.split4 ha4 with rfl | ha6
    · exact five17_four hr h227 hb hc h
    · exact five17_six hr hr251 ha6 hb hc h
  · exact small h (upper 5 (by decide) le_rfl) (upper 17 (by decide) le_rfl)
      (upper 257 (by decide) h257) (by norm_num [cap])

private theorem five19 {r a b c : ℕ} (hr : r.Prime)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 19 r a b c) :
    False := by
  rcases gap 53 59 hr (by decide +kernel) with hr53 | h59
  · exact large h (at_base 2 ha.two) (at_base 2 hb.two) (lower 53 2 hr.pos hr53 hc.two)
      (by norm_num [ratio2])
  rcases gap 89 97 hr (by decide +kernel) with hr89 | h97
  · rcases ha.split2 with rfl | ha4
    · exact small h le_rfl (upper 19 (by decide) le_rfl) (upper 59 (by decide) h59)
        (by norm_num [ratio2, cap])
    · exact large h (at_base 4 ha4) (at_base 2 hb.two) (lower 89 2 hr.pos hr89 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h (upper 5 (by decide) le_rfl) (upper 19 (by decide) le_rfl)
      (upper 97 (by decide) h97) (by norm_num [cap])

private theorem five23 {r a b c : ℕ} (hr : r.Prime)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 23 r a b c) :
    False := by
  rcases gap 31 37 hr (by decide +kernel) with hr31 | h37
  · exact large h (at_base 2 ha.two) (at_base 2 hb.two) (lower 31 2 hr.pos hr31 hc.two)
      (by norm_num [ratio2])
  rcases gap 47 53 hr (by decide +kernel) with hr47 | h53
  · rcases ha.split2 with rfl | ha4
    · exact small h le_rfl (upper 23 (by decide) le_rfl) (upper 37 (by decide) h37)
        (by norm_num [ratio2, cap])
    · exact large h (at_base 4 ha4) (at_base 2 hb.two) (lower 47 2 hr.pos hr47 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h (upper 5 (by decide) le_rfl) (upper 23 (by decide) le_rfl)
      (upper 53 (by decide) h53) (by norm_num [cap])

private theorem five29 {r a b c : ℕ} (hr : r.Prime) (hqr : 29 < r)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 29 r a b c) :
    False := by
  rcases gap 29 31 hr (by decide +kernel) with hr29 | h31
  · omega
  rcases gap 31 37 hr (by decide +kernel) with hr31 | h37
  · rcases ha.split2 with rfl | ha4
    · exact small h le_rfl (upper 29 (by decide) le_rfl) (upper 31 (by decide) h31)
        (by norm_num [ratio2, cap])
    · exact large h (at_base 4 ha4) (at_base 2 hb.two) (lower 31 2 hr.pos hr31 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h (upper 5 (by decide) le_rfl) (upper 29 (by decide) le_rfl)
      (upper 37 (by decide) h37) (by norm_num [cap])

private theorem five {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 5 q r a b c) :
    False := by
  rcases gap 13 17 hq (by decide +kernel) with hq13 | h17
  · have hz : ratio 1 0 ≤ ratio r c := ratio_one r c
    exact large h (at_base 2 ha.two) (lower 13 2 hq.pos hq13 hb.two) hz
      (by norm_num [ratio2, show ratio 1 0 = 1 from rfl])
  rcases gap 17 19 hq (by decide +kernel) with hq17 | h19
  · have hq' := hq17.antisymm h17
    subst q
    exact five17 hr ha hb hc h
  rcases gap 19 23 hq (by decide +kernel) with hq19 | h23
  · have hq' := hq19.antisymm h19
    subst q
    exact five19 hr ha hb hc h
  rcases gap 23 29 hq (by decide +kernel) with hq23 | h29
  · have hq' := hq23.antisymm h23
    subst q
    exact five23 hr ha hb hc h
  rcases gap 29 31 hq (by decide +kernel) with hq29 | h31
  · have hq' := hq29.antisymm h29
    subst q
    exact five29 hr hqr ha hb hc h
  rcases gap 31 37 hr (by decide +kernel) with hr31 | h37
  · omega
  · exact small h (upper 5 (by decide) le_rfl) (upper 31 (by decide) h31)
      (upper 37 (by decide) h37) (by norm_num [cap])

private theorem seven13 {r a b c : ℕ} (hr : r.Prime)
    (ha : Exponent a) (hb : Exponent b) (hc : Exponent c) (h : Band 7 13 r a b c) :
    False := by
  rcases gap 17 19 hr (by decide +kernel) with hr17 | h19
  · exact large h (at_base 2 ha.two) (at_base 2 hb.two) (lower 17 2 hr.pos hr17 hc.two)
      (by norm_num [ratio2])
  rcases gap 19 23 hr (by decide +kernel) with hr19 | h23
  · have hr' := hr19.antisymm h19
    subst r
    rcases ha.split2 with rfl | ha4
    · exact small h le_rfl (upper 13 (by decide) le_rfl) (upper 19 (by decide) le_rfl)
        (by norm_num [ratio2, cap])
    rcases hb.split2 with rfl | hb4
    · rcases hc.split2 with rfl | hc4
      · exact small h (upper 7 (by decide) le_rfl) le_rfl le_rfl
          (by norm_num [ratio2, cap])
      · exact large h (at_base 4 ha4) le_rfl (at_base 4 hc4)
          (by norm_num [ratio2, ratio4])
    · exact large h (at_base 4 ha4) (at_base 4 hb4) (at_base 2 hc.two)
        (by norm_num [ratio2, ratio4])
  · exact small h (upper 7 (by decide) le_rfl) (upper 13 (by decide) le_rfl)
      (upper 23 (by decide) h23) (by norm_num [cap])

private theorem seven {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hpq : 7 < q) (hqr : q < r) (ha : Exponent a) (hb : Exponent b) (hc : Exponent c)
    (h : Band 7 q r a b c) : False := by
  rcases gap 7 11 hq (by decide +kernel) with hq7 | h11
  · omega
  rcases gap 11 13 hq (by decide +kernel) with hq11 | h13
  · have hq' := hq11.antisymm h11
    subst q
    rcases gap 23 29 hr (by decide +kernel) with hr23 | h29
    · exact large h (at_base 2 ha.two) (at_base 2 hb.two) (lower 23 2 hr.pos hr23 hc.two)
        (by norm_num [ratio2])
    · exact small h (upper 7 (by decide) le_rfl) (upper 11 (by decide) le_rfl)
        (upper 29 (by decide) h29) (by norm_num [cap])
  rcases gap 13 17 hq (by decide +kernel) with hq13 | h17
  · have hq' := hq13.antisymm h13
    subst q
    exact seven13 hr ha hb hc h
  rcases gap 17 19 hr (by decide +kernel) with hr17 | h19
  · omega
  · exact small h (upper 7 (by decide) le_rfl) (upper 17 (by decide) h17)
      (upper 19 (by decide) h19) (by norm_num [cap])

private theorem ordered_three {s : Finset ℕ} (hs : s.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s = {p, q, r} ∧ ∀ x ∈ s, p ≤ x := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s (fun x => x) hne
  have hcard : (s.erase p).card = 2 := by
    simp [Finset.card_erase_of_mem hp, hs]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
  have hlt (z : ℕ) (hz : z ∈ s.erase p) : p < z := by
    obtain ⟨hzp, hzs⟩ := Finset.mem_erase.mp hz
    exact lt_of_le_of_ne (hmin z hzs) hzp.symm
  have hx := hlt x (by rw [hpair]; simp)
  have hy := hlt y (by rw [hpair]; simp)
  have he : s = insert p ({x, y} : Finset ℕ) := by rw [← hpair, Finset.insert_erase hp]
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨p, x, y, hx, h, he, hmin⟩
  · rw [Finset.pair_comm x y] at he
    exact ⟨p, y, x, hy, h, he, hmin⟩

private theorem exclude_three {m : ℕ} (hm : 1 < m) (hs : IsSquare m)
    (hcard : m.primeFactors.card = 3) (hmin : ∀ p ∈ m.primeFactors, 4 ≤ p)
    (hd : 5 ∣ m ∨ 7 ∣ m) (he : 1 + 3 * σ 1 m = 4 * m) : False := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, q, r, hpq, hqr, hset, hleast⟩ := ordered_three hcard
  have hpm : p ∈ m.primeFactors := by rw [hset]; simp
  have hqm : q ∈ m.primeFactors := by rw [hset]; simp
  have hrm : r ∈ m.primeFactors := by rw [hset]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hr := Nat.prime_of_mem_primeFactors hrm
  have ha := exponent_of_mem hs hpm
  have hb := exponent_of_mem hs hqm
  have hc := exponent_of_mem hs hrm
  have hp4 := hmin p hpm
  have hp7 : p ≤ 7 := by
    rcases hd with hd | hd
    · exact (hleast 5 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm0⟩)).trans (by decide)
    · exact hleast 7 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hm0⟩)
  have h5 : 5 ≤ p := by
    rcases gap 3 5 hp (by decide +kernel) with h | h
    · omega
    · exact h
  have hprod : m = p ^ m.factorization p * q ^ m.factorization q * r ^ m.factorization r := by
    have hf := Nat.prod_primeFactors_pow_factorization hm0
    have hpnot : p ∉ ({q, r} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hqr).ne]
    have hqnot : q ∉ ({r} : Finset ℕ) := by simp [hqr.ne]
    rw [hset, Finset.prod_insert hpnot, Finset.prod_insert hqnot, Finset.prod_singleton,
      ← mul_assoc] at hf
    exact hf
  rw [hprod] at he
  have h := band_of_equation hp hq hr h5 hpq hqr ha hb hc he
  rcases gap 5 7 hp (by decide +kernel) with hp5 | h7
  · have ep := hp5.antisymm h5
    subst p
    exact five hq hr hqr ha hb hc h
  · have ep := hp7.antisymm h7
    subst p
    exact seven hq hr hpq hqr ha hb hc h

end OMA.ThreePrimeBounds

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m _ hm hs hcard
  dsimp only
  intro _ _ hmin hd he
  exact OMA.ThreePrimeBounds.exclude_three hm hs hcard hmin hd he
