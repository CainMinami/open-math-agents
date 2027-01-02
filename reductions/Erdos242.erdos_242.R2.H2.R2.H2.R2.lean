import OMAReductions.R_Erdos242_erdos_242_R2_H2_R2

-- Reduction Erdos242.erdos_242.R2.H2.R2.H2.R2 of step Erdos242.erdos_242.R2.H2.R2.H2
-- Credit: @MonMothma1ABY

/-!
Paired divisors for the surviving primes in Erdos242.

At r = 3 mod 4 consider both 4a = p+r and 4a = rp+1.
Two divisors u < v of a with r dividing u+v give complementary
divisors d = u(a/v) and e = v(a/u) of a squared. They supply
the remaining two unit fractions after removing 1/a or 1/(pa).
Thus a counterexample occupies at most half the unit classes at
every such shift below p. The proof also gives two direct tests
that work with sparse sets of divisors.

The shifts 3 and 7 and five more linear forms give exclusions on
whole sets of divisors. At 11 and 23 write a = ((r+1)/4)m. Testing
the multiples of 1, q, d and qd for qd dividing m leaves two cases.
In H1 every prime factor of each of the four values of m is a
quadratic residue. In H2 some value of m has an exceptional prime
factor q, and every divisor of its cofactor belongs to three classes.
Both cases ask for any one of three arithmetic certificates.
All the unit fraction constructions and strict inequalities are local.

Related divisor criteria appear in the parent reduction and in
B. Dahan, Sieve dimension and search depth for the Erdos-Straus
conjecture (arXiv 2608.24035), and Composite witness sieves
(arXiv 2611.08717).
-/

namespace OMA.R_Erdos242_erdos_242_R2_H2_R2_H2_R2

private theorem clear_denominators {p r a b c y z : ℕ}
    (hr : 0 < r) (hlt : r < p) (ha : p + r = 4 * a)
    (hs : b * c = (p * a)^2) (hbc : b < c)
    (hy : p * a + b = r * y) (hz : p * a + c = r * z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hp : 0 < p := hr.trans hlt
  have hapos : 0 < a := by omega
  have hay : a < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← hy]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hapos) (Nat.le_add_right _ _)
  have hyz : y < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    omega
  have hy' := hapos.trans hay
  have hz' := hy'.trans hyz
  have hprod : r * (r * y * z) = r * (p * a * (y + z)) := by
    calc
      r * (r * y * z) = (r * y) * (r * z) := by ring
      _ = (p * a + b) * (p * a + c) := by rw [hy, hz]
      _ = p * a * ((p * a + b) + (p * a + c)) := by nlinarith only [hs]
      _ = r * (p * a * (y + z)) := by rw [hy, hz]; ring
  have he : 4 * a * y * z = p * (a * y + a * z + y * z) := by
    rw [← ha]
    nlinarith only [Nat.eq_of_mul_eq_mul_left hr hprod]
  refine ⟨a, y, z, hapos, hay, hyz, ?_⟩
  have he' : 4 * (a : ℚ) * y * z = p * (a * y + a * z + y * z) := by exact_mod_cast he
  field_simp
  linarith only [he']

-- Divisibility for one factor passes to its complementary factor.
private theorem partner {r a d e : ℕ} (hd : r.Coprime d)
    (hde : d * e = a^2) (h : r ∣ a + d) : r ∣ a + e := by
  apply hd.dvd_of_dvd_mul_left
  rw [Nat.mul_add, hde]
  rw [show d * a + a^2 = a * (a + d) by ring]
  exact dvd_mul_of_dvd_right h a

private theorem shift_square {p r a d : ℕ} (hr : 0 < r) (hlt : r < p)
    (ha : p + r = 4 * a) (hc : Nat.Coprime r a) (hd : d ∣ a^2)
    (hit : (d < a ∧ r ∣ a + d) ∨ r ∣ 4 * d + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hpos : 0 < a := by omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hcd := Nat.Coprime.of_dvd_right hd (hc.pow_right 2)
  obtain ⟨e, he⟩ := hd
  have hp : 0 < p := by omega
  rcases hit with ⟨hda, hr'⟩ | hr'
  · have hde : d < e := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [← he, sq]
      exact Nat.mul_self_lt_mul_self hda
    have h₁ : r ∣ p * a + p * d := by
      rw [← Nat.mul_add]
      exact dvd_mul_of_dvd_right hr' _
    have h₂ : r ∣ p * a + p * e := by
      rw [← Nat.mul_add]
      exact dvd_mul_of_dvd_right (partner hcd he.symm hr') _
    obtain ⟨y, hy⟩ := h₁
    obtain ⟨z, hz⟩ := h₂
    apply clear_denominators hr hlt ha _ (Nat.mul_lt_mul_of_pos_left hde hp) hy hz
    rw [mul_pow, he]
    ring
  · have hh : r ∣ p * d + a := by
      have h : r ∣ (p * d + a) + r * d := by
        rw [show p * d + a + r * d = (p + r) * d + a by ring, ha,
          show 4 * a * d + a = a * (4 * d + 1) by ring]
        exact dvd_mul_of_dvd_right hr' _
      exact (Nat.dvd_add_iff_left (dvd_mul_right r d)).mpr h
    have h₁ : r ∣ p * a + e := by
      apply hcd.dvd_of_dvd_mul_left
      rw [Nat.mul_add, ← he, show d * (p * a) + a^2 = a * (p * d + a) by ring]
      exact dvd_mul_of_dvd_right hh _
    have h₂ : r ∣ p * a + p^2 * d := by
      rw [show p * a + p^2 * d = p * (p * d + a) by ring]
      exact dvd_mul_of_dvd_right hh _
    have he_lt : e < p^2 * d := by
      calc
        e ≤ a^2 := Nat.le_of_dvd (by positivity) ⟨d, by rw [he, mul_comm]⟩
        _ < p^2 := by rw [sq, sq]; exact Nat.mul_self_lt_mul_self (by omega)
        _ ≤ p^2 * d := Nat.le_mul_of_pos_right _ hd0
    obtain ⟨y, hy⟩ := h₁
    obtain ⟨z, hz⟩ := h₂
    apply clear_denominators hr hlt ha _ he_lt hy hz
    rw [mul_pow, he]
    ring

private theorem shift_coprime {p r a : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hlt : r < p) (ha : p + r = 4 * a) : r.Coprime a := by
  have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr fun h =>
    hlt.not_ge (Nat.le_of_dvd hr h)
  have hh := Nat.gcd_dvd_left r a
  have hd : Nat.gcd r a ∣ p := by
    apply (Nat.dvd_add_iff_left hh).mpr
    rw [ha]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  exact Nat.dvd_one.mp (show Nat.gcd r a ∣ 1 by
    have hx := Nat.dvd_gcd hd hh
    rwa [hc.gcd_eq_one] at hx)

private theorem factor_hit {r a u v : ℕ} (ha : 0 < a) (hu : 0 < u) (huv : u < v)
    (hd : u * v ∣ a) (h : r ∣ u + v) :
    ∃ d : ℕ, d ∣ a^2 ∧ d < a ∧ r ∣ a + d := by
  obtain ⟨b, rfl⟩ := hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left ha
  refine ⟨u * u * b, ⟨v * v * b, by ring⟩, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left huv hu) hb
  · rw [show u * v * b + u * u * b = (u + v) * (u * b) by ring]
    exact dvd_mul_of_dvd_left h _

-- For 4a = rp+1 the last denominator is pa.
private theorem reflected {p r a d : ℕ} (hp : 2 < p) (hr : 0 < r)
    (ha : r * p + 1 = 4 * a) (hc : Nat.Coprime r a)
    (hd : d ∣ a^2) (hda : d < a) (hit : r ∣ a + d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hcd := Nat.Coprime.of_dvd_right hd (hc.pow_right 2)
  obtain ⟨e, he⟩ := hd
  have hde : d < e := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [← he, sq]
    exact Nat.mul_self_lt_mul_self hda
  obtain ⟨y, hy⟩ := hit
  obtain ⟨z, hz⟩ := partner hcd he.symm ⟨y, hy⟩
  have hapos : 0 < a := by omega
  have hy' : 0 < y := Nat.pos_of_mul_pos_left (by omega : 0 < r * y)
  have hyz : y < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    omega
  have hzt : z < p * a := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← mul_assoc]
    have hle : e ≤ a^2 := Nat.le_of_dvd (by positivity) ⟨d, by rw [he, mul_comm]⟩
    nlinarith only [hle, hz, congrArg (· * a) ha, hapos, Nat.mul_le_mul_left a (show 1 ≤ a from hapos)]
  have hprod : r * (r * y * z) = r * (a * (y + z)) := by
    calc
      r * (r * y * z) = (r * y) * (r * z) := by ring
      _ = (a + d) * (a + e) := by rw [hy, hz]
      _ = a * ((a + d) + (a + e)) := by nlinarith only [he]
      _ = r * (a * (y + z)) := by rw [hy, hz]; ring
  have hrel := Nat.eq_of_mul_eq_mul_left hr hprod
  have heq : 4 * a * y * z = a * (p * (y + z)) + y * z := by
    rw [← ha]
    nlinarith only [congrArg (· * p) hrel]
  refine ⟨y, z, p * a, hy', hyz, hzt, ?_⟩
  have he' : 4 * (a : ℚ) * y * z = a * (p * (y + z)) + y * z := by exact_mod_cast heq
  have hz' := hy'.trans hyz
  push_cast
  field_simp
  linarith only [he']

private theorem opposite_hit {r a u v : ℕ} (ha : 0 < a) (huv : u < v)
    (hu : u ∣ a) (hv : v ∣ a) (h : r ∣ u + v) :
    ∃ d : ℕ, d ∣ a^2 ∧ d < a ∧ r ∣ a + d := by
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hu
  refine ⟨u * b, ⟨v * c, ?_⟩, ?_, ?_⟩
  · calc
      a^2 = (u * c) * (v * b) := by rw [← hb, ← hc, sq]
      _ = u * b * (v * c) := by ring
  · have hbp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ ha : 0 < v * b)
    rw [hb]
    exact Nat.mul_lt_mul_of_pos_right huv hbp
  · rw [hb, add_comm, ← Nat.add_mul]
    exact dvd_mul_of_dvd_left h _

private theorem either_coprime {p r a : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hrp : r < p) (ha : p + r = 4*a ∨ r*p+1 = 4*a) : r.Coprime a := by
  rcases ha with ha | ha
  · exact shift_coprime hp hr hrp ha
  · have hh := Nat.gcd_dvd_left r a
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hh p)).mpr
    rw [ha]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

private theorem either_shift {p r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 0 < r) (hrp : r < p)
    (ha : p + r = 4 * a ∨ r * p + 1 = 4 * a)
    (hit : ∃ d : ℕ, d ∣ a^2 ∧ d < a ∧ r ∣ a + d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d, hd, hda, h⟩ := hit
  have hc := either_coprime hp hr hrp ha
  rcases ha with ha | ha
  · exact shift_square hr hrp ha hc hd (Or.inl ⟨hda,h⟩)
  · exact reflected hp2 hr ha hc hd hda h

-- Count the residue set and its negative inside the units modulo r.
private theorem opposite_of_many {r a : ℕ} (hr : r % 4 = 3) (ha : 0 < a)
    (hcop : r.Coprime a)
    (hs : Nat.totient r < 2 * (a.divisors.image fun u => u % r).card) :
    ∃ d : ℕ, d ∣ a^2 ∧ d < a ∧ r ∣ a + d := by
  let S := a.divisors.image fun u => u % r
  have hb : ∀ n ∈ S, 0 < n ∧ n < r ∧ r.Coprime n := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    have hd := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hu).1 hcop
    have hco : r.Coprime (u % r) := by
      show r.gcd (u%r) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec r u]
      exact hd
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ (by omega), hco⟩
    intro h
    have := hco.gcd_eq_one
    rw [h, Nat.gcd_zero_right] at this
    omega
  let T := S.image fun n => r - n
  have hc : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have := hb u hu
    have := hb v hv
    change r - u = r - v at huv
    omega
  have hle : (S ∪ T).card ≤ Nat.totient r := by
    rw [Nat.totient]
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.mp hu with h | h
    · exact ⟨(hb u h).2.1, (hb u h).2.2⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hpos,hlt,hc'⟩ := hb n hn
      refine ⟨by omega, ?_⟩
      have hh := Nat.gcd_dvd_left (r-n) r
      have hh' := Nat.gcd_dvd_right (r-n) r
      have hdn : Nat.gcd (r-n) r ∣ n := by
        have := Nat.dvd_sub hh' hh
        rwa [show r - (r-n) = n by omega] at this
      have := Nat.dvd_gcd hh' hdn
      rw [hc'.gcd_eq_one] at this
      exact Nat.Coprime.symm (show (r-n).Coprime r from Nat.dvd_one.mp this)
  have hn : ¬ Disjoint S T := by
    intro hh
    rw [Finset.card_union_of_disjoint hh, hc] at hle
    change Nat.totient r < 2 * S.card at hs
    omega
  obtain ⟨n, hn, hn'⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hn'
  have hm' := hb m hm
  have hnm : n + m = r := by change r - m = n at hmn; omega
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
  have hsum : r ∣ u + v := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hnm, Nat.mod_self]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact opposite_hit ha huv (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1 hsum
  · omega
  · rw [add_comm] at hsum
    exact opposite_hit ha hvu (Nat.mem_divisors.mp hv).1 (Nat.mem_divisors.mp hu).1 hsum

private theorem hit_three {a q : ℕ} (ha : 0 < a) (hq : q ∣ a) (h : q % 3 = 2) :
    ∃ d : ℕ, d ∣ a^2 ∧ d < a ∧ 3 ∣ a + d := by
  apply factor_hit (u := 1) (v := q) ha (by decide) (by omega)
  · simpa only [one_mul] using hq
  · omega

private theorem hit_seven {a q : ℕ} (ha : 0 < a) (hq : q ∣ a)
    (h : q % 7 ∈ [3,5,6]) :
    ∃ d : ℕ, d ∣ (2*a)^2 ∧ d < 2*a ∧ 7 ∣ 2*a + d := by
  have h2 : 2 * q ∣ 2 * a := Nat.mul_dvd_mul_left _ hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · apply factor_hit (u := 1) (v := 2*q) (by omega) (by decide) (by omega)
    · simpa only [one_mul] using h2
    · omega
  · exact factor_hit (u := 2) (v := q) (by omega) (by decide) (by omega) h2 (by omega)
  · apply factor_hit (u := 1) (v := q) (by omega) (by decide) (by omega)
    · rw [one_mul]; exact dvd_mul_of_dvd_right hq 2
    · omega

-- A product with r dividing u+v supplies the two small factors directly.
private theorem from_product {p r u v w : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : p + r = 4 * (u*v*w)) (hd : r ∣ u + v) (hne : u ≠ v) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hpos : 0 < u*v*w := by omega
  have hw : 0 < w := Nat.pos_of_mul_pos_left hpos
  have huv : 0 < u*v := Nat.pos_of_mul_pos_right hpos
  have hu : 0 < u := Nat.pos_of_mul_pos_right huv
  have hv : 0 < v := Nat.pos_of_mul_pos_left huv
  have hr := Nat.pos_of_dvd_of_pos hd (by omega)
  have hrp : r < p := by
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.le_mul_of_pos_right u hv
    have := Nat.le_mul_of_pos_left v hu
    have := Nat.le_mul_of_pos_right (u*v) hw
    omega
  apply either_shift hp hp2 hr hrp (Or.inl ha)
  rcases lt_or_gt_of_ne hne with h | h
  · exact factor_hit hpos hu h (dvd_mul_right _ _) hd
  · rw [add_comm] at hd
    exact factor_hit hpos hv h ⟨w, by rw [mul_comm v]⟩ hd

private theorem plus_linear {p u c d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (_hu : 0 < u) (hc : 0 < c)
    (h24 : p % 24 = 1) (hd : d ∣ c*p + u)
    (hd1 : 4*u*c ∣ d+1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨w, hw⟩ := hd1
  have he : c * (4 * (u*v*w)) = c*p + (u+v) := by
    calc
      _ = (4*u*c*w)*v := by ring
      _ = (d+1)*v := by rw [hw]
      _ = c*p+(u+v) := by nlinarith only [hv]
  have hdiv : c ∣ u+v := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right c p)).mpr
    rw [← he]
    exact dvd_mul_right _ _
  obtain ⟨r, hr⟩ := hdiv
  have ha : p + r = 4 * (u*v*w) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [he, hr, Nat.mul_add]
  have hdv : r ∣ u + v := ⟨c, by rw [hr, mul_comm]⟩
  have hne : u ≠ v := by
    intro h
    subst v
    have hdr : r ∣ p := by
      apply (Nat.dvd_add_iff_left (dvd_refl r)).mpr
      rw [ha, show 4*(u*u*w) = (u+u)*(2*u*w) by ring]
      exact dvd_mul_of_dvd_left hdv _
    rcases hp.eq_one_or_self_of_dvd r hdr with h|h <;> omega
  exact from_product hp hp2 ha hdv hne

private theorem times_linear {p b d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h24 : p % 24 = 1) (hb : 0 < b)
    (hd : d ∣ 4*b*p+1) (hd' : 4*b ∣ d+1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨f, hf⟩ := hd
  obtain ⟨u, hu⟩ := hd'
  have hf' : 4*b ∣ f+1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right (4*b) p)).mpr
    refine ⟨u*f, ?_⟩
    nlinarith only [congrArg (· * f) hu, hf]
  obtain ⟨v, hv⟩ := hf'
  have ha : p+(u+v) = 4*(u*v*b) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*b by omega)
    calc
      _ = d*f+1+d+f := by nlinarith only [hf,hu,hv]
      _ = (d+1)*(f+1) := by ring
      _ = _ := by rw [hu,hv]; ring
  have hne : u ≠ v := by intro hh; rw [hh] at ha; omega
  exact from_product hp hp2 ha (dvd_refl _) hne

private theorem refine_eight {n q : ℕ} (hn : 3 ∣ n) (hq : q ∣ n)
    (h : q % 8 = 5 ∨ q % 8 = 7) : ∃ d : ℕ, d ∣ n ∧ d % 8 = 7 := by
  rcases h with h|h
  · by_cases h3 : 3 ∣ q
    · obtain ⟨b, rfl⟩ := h3
      exact ⟨b, dvd_trans (dvd_mul_left _ _) hq, by omega⟩
    · have hc : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr h3
      exact ⟨3*q, hc.mul_dvd_of_dvd_of_dvd hn hq, by omega⟩
  · exact ⟨q, hq, h⟩

private theorem blocked {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h24 : p % 24 = 1) (hp7 : 7 < p)
    (hno : ¬ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    (∀ q : ℕ, (q ∣ (p+3)/4 ∨ q ∣ (3*p+1)/4) → q%3 ≠ 2) ∧
    (∀ q : ℕ, (q ∣ (p+7)/8 ∨ q ∣ (7*p+1)/8) → q%7 ∉ [3,5,6]) ∧
    (∀ q : ℕ, (q ∣ p+1 ∨ q ∣ 4*p+1) → q%4 ≠ 3) ∧
    (∀ q : ℕ, (q ∣ p+2 ∨ q ∣ 2*p+1 ∨ q ∣ 8*p+1) → q%8 ≠ 5 ∧ q%8 ≠ 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q (h|h) hm
    · apply hno
      apply either_shift (r := 3) (a := (p+3)/4) hp hp2 (by decide) (by omega) (Or.inl (by omega))
      exact hit_three (by omega) h hm
    · apply hno
      apply either_shift (r := 3) (a := (3*p+1)/4) hp hp2 (by decide) (by omega) (Or.inr (by omega))
      exact hit_three (by omega) h hm
  · rintro q (h|h) hm
    · apply hno
      apply either_shift (r := 7) (a := 2*((p+7)/8)) hp hp2 (by decide) hp7 (Or.inl (by omega))
      exact hit_seven (by omega) h hm
    · apply hno
      apply either_shift (r := 7) (a := 2*((7*p+1)/8)) hp hp2 (by decide) hp7 (Or.inr (by omega))
      exact hit_seven (by omega) h hm
  · rintro q (h|h) hm
    · exact hno (plus_linear (c := 1) (u := 1) (d := q) hp hp2 (by decide) (by decide)
        h24 (by simpa using h) (by omega))
    · exact hno (times_linear (b := 1) (d := q) hp hp2 h24 (by decide) h (by omega))
  · intro q h
    apply not_or.mp
    intro hm
    apply hno
    rcases h with h|h|h
    · obtain ⟨d, hd, he⟩ := refine_eight (by omega) h hm
      exact plus_linear (c := 1) (u := 2) (d := d) hp hp2 (by decide) (by decide)
        h24 (by simpa using hd) (by omega)
    · obtain ⟨d, hd, he⟩ := refine_eight (by omega) h hm
      exact plus_linear (c := 2) (u := 1) hp hp2 (by decide) (by decide) h24 hd (by omega)
    · obtain ⟨d, hd, he⟩ := refine_eight (by omega) h hm
      exact times_linear (b := 2) hp hp2 h24 (by decide) hd (by omega)

private theorem few_classes {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hno : ¬ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) (r a : ℕ) (hr : r%4 = 3) (hrp : r < p)
    (ha : p+r = 4*a ∨ r*p+1 = 4*a) :
    2 * (a.divisors.image fun d => d%r).card ≤ Nat.totient r := by
  have hr0 : 0 < r := by omega
  by_contra! hs
  exact hno (either_shift hp hp2 hr0 hrp ha (opposite_of_many hr (by omega)
    (either_coprime hp hr0 hrp ha) hs))

private theorem no_sum {p r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hno : ¬ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)
    (hr : r%4 = 3) (hrp : r < p) (ha : p+r = 4*a ∨ r*p+1 = 4*a)
    {u v : ℕ} (hu : u ∣ a) (hv : v ∣ a) : ¬ r ∣ u+v := by
  have hr0 : 0 < r := by omega
  intro hh
  apply hno
  apply either_shift hp hp2 hr0 hrp ha
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact opposite_hit (by omega) huv hu hv hh
  · have hc := Nat.Coprime.of_dvd_right hu (either_coprime hp hr0 hrp ha)
    rw [← two_mul] at hh
    have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hh)
    omega
  · rw [add_comm] at hh
    exact opposite_hit (by omega) hvu hv hu hh

-- The finite tests below check every residue pair x, y of q, d.
-- Their product is available because d divides the cofactor of q.
private theorem separate {p r t m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hno : ¬ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)
    (hr : r%4 = 3) (hrp : r < p) (ha : p+r = 4*(t*m) ∨ r*p+1 = 4*(t*m))
    (D Q E : List ℕ) (hD : ∀ i ∈ D, i ∣ t)
    (htab : ∀ x ∈ List.range r, ∀ y ∈ List.range r, x ≠ 0 → y ≠ 0 →
      (∀ i ∈ D, ∀ j ∈ D,
        (i*x+j)%r ≠ 0 ∧ (i*y+j)%r ≠ 0 ∧
        (i*x+j*y)%r ≠ 0 ∧ (i*(x*y)+j)%r ≠ 0) →
      x ∈ Q ∨ (x ∈ E ∧ (y = 1 ∨ y ∈ E))) :
    (∀ q : ℕ, q.Prime → q ∣ m → q%r ∈ Q) ∨
    (∃ q b : ℕ, q.Prime ∧ m = q*b ∧ q%r ∈ E ∧
      ∀ d : ℕ, d ∣ b → d%r = 1 ∨ d%r ∈ E) := by
  by_cases h : ∀ q : ℕ, q.Prime → q ∣ m → q%r ∈ Q
  · exact Or.inl h
  push Not at h
  obtain ⟨q,hq,hqm,hbad⟩ := h
  obtain ⟨b,hb⟩ := hqm
  have hq' : q ∣ m := ⟨b,hb⟩
  have hr0 : 0 < r := by omega
  have hnz : ∀ u : ℕ, u ∣ m → u%r ≠ 0 := by
    intro u hu h
    have hd : r ∣ t*m := dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_of_mod_eq_zero h) hu) _
    have hc := Nat.Coprime.of_dvd_right hd (either_coprime hp hr0 hrp ha)
    have := hc.gcd_eq_one
    rw [Nat.gcd_self] at this
    omega
  have avoid : ∀ d : ℕ, d ∣ b → q%r ∈ E ∧ (d%r = 1 ∨ d%r ∈ E) := by
    intro d hd
    have hdm : d ∣ m := by rw [hb]; exact dvd_mul_of_dvd_right hd _
    have hqd : q*d ∣ m := by rw [hb]; exact Nat.mul_dvd_mul_left q hd
    apply Or.resolve_left _ hbad
    apply htab _ (List.mem_range.mpr (Nat.mod_lt q hr0)) _ (List.mem_range.mpr (Nat.mod_lt d hr0)) (hnz q hq') (hnz d hdm)
    intro i hi j hj
    have hij := hD i hi
    have hj' := hD j hj
    have hjm : j ∣ t*m := dvd_mul_of_dvd_left hj' _
    have h₁ := no_sum hp hp2 hno hr hrp ha (Nat.mul_dvd_mul hij hq') hjm
    have h₂ := no_sum hp hp2 hno hr hrp ha (Nat.mul_dvd_mul hij hdm) hjm
    have h₃ := no_sum hp hp2 hno hr hrp ha (Nat.mul_dvd_mul hij hq') (Nat.mul_dvd_mul hj' hdm)
    have h₄ := no_sum hp hp2 hno hr hrp ha (Nat.mul_dvd_mul hij hqd) hjm
    simp only [Nat.dvd_iff_mod_eq_zero] at h₁ h₂ h₃ h₄
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.add_mod, Nat.mul_mod i (q%r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact h₁
    · rw [Nat.add_mod, Nat.mul_mod i (d%r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact h₂
    · rw [Nat.add_mod, Nat.mul_mod i (q%r), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod j (d%r), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact h₃
    · rw [Nat.add_mod, Nat.mul_mod i, ← Nat.mul_mod q d, ← Nat.mul_mod, ← Nat.add_mod]
      exact h₄
  exact Or.inr ⟨q,b,hq,hb,(avoid 1 (one_dvd _)).1, fun d hd => (avoid d hd).2⟩

set_option maxHeartbeats 1200000 in
private theorem profiles {p : ℕ} (hp : p.Prime) (hp23 : 23 < p)
    (hno : ¬ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) (r m : ℕ) (hr : r ∈ [11,23])
    (hm : p+r = (r+1)*m ∨ r*p+1 = (r+1)*m) :
    (∀ q : ℕ, q.Prime → q ∣ m →
      q%r ∈ (if r=11 then [1,3,4,5,9] else [1,2,3,4,6,8,9,12,13,16,18])) ∨
    (∃ q b : ℕ, q.Prime ∧ m = q*b ∧ q%r ∈ (if r=11 then [2,6] else [5,14]) ∧
      ∀ d : ℕ, d ∣ b → d%r = 1 ∨ d%r ∈ (if r=11 then [2,6] else [5,14])) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl
  · exact separate (r := 11) (t := 3) (m := m) hp (by omega) hno (by decide) (by omega)
      (by omega) [1,3] [1,3,4,5,9] [2,6] (by decide) (by decide +kernel)
  · exact separate (r := 23) (t := 6) (m := m) hp (by omega) hno (by decide) hp23
      (by omega) [1,2,3,6] [1,2,3,4,6,8,9,12,13,16,18] [5,14] (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 < p →
  p%9240 ∈ [1,169,289,361,529,841,961,1369,1681,1849,2041,2209,
  2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,
  5329,5569,6169,6241,6889,7561,7681,7921,8089,8761] →
  ¬ (p%9=7 ∧ (p%11=2 ∨ p%11=6)) →
  ¬ (p%16=9 ∧ (p%23=5 ∨ p%23=14)) →
  p%13 ∉ [5,6,11] →
  p%17 ∉ [10,11,12,14] →
  p%19 ∉ [8,12,14,15,18] →
  p%23 ∉ [7,10,11,15,17,19,20,21,22] →
  p%29 ∉ [14,18,19,21,26,27] →
  p%31 ∉ [15,22,23,24,27,29,30] →
  p%37 ∉ [18,22,29,35] →
  p%41 ∉ [26,27,30,34,35,38] →
  p%43 ∉ [20,28,32,39,42] →
  p%47 ∉ [11,15,20,22,23,31,35,39,40,41,43,44,45,46] →
  (∀ q : ℕ, (q∣(p+3)/4 ∨ q∣(3*p+1)/4) → q%3≠2) →
  (∀ q : ℕ, (q∣(p+7)/8 ∨ q∣(7*p+1)/8) → q%7 ∉ [3,5,6]) →
  (∀ q : ℕ, (q∣p+1 ∨ q∣4*p+1) → q%4≠3) →
  (∀ q : ℕ, (q∣p+2 ∨ q∣2*p+1 ∨ q∣8*p+1) → q%8≠5 ∧ q%8≠7) →
  (∀ r a : ℕ, r%4 = 3 → r ≤ 15 → (p+r=4*a ∨ r*p+1=4*a) →
    2*(a.divisors.image fun d => d%r).card ≤ r.totient) →
  (∀ r m : ℕ, r ∈ [11,23] → (p+r=(r+1)*m ∨ r*p+1=(r+1)*m) →
    ∀ q : ℕ, q.Prime → q∣m → q%r ∈ (if r=11 then [1,3,4,5,9] else [1,2,3,4,6,8,9,12,13,16,18])) →
  (∃ r a : ℕ, r%4 = 3 ∧ r < p ∧ (p+r=4*a ∨ r*p+1=4*a) ∧
    r.totient < 2*(a.divisors.image fun d => d%r).card) ∨
  (∃ u c d : ℕ, 0 < u ∧ 0 < c ∧ d ∣ c*p+u ∧ 4*u*c ∣ d+1) ∨
  (∃ r a d : ℕ, 0 < r ∧ r < p ∧ p+r=4*a ∧ d ∣ a^2 ∧ r ∣ 4*d+1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 < p →
  p%9240 ∈ [1,169,289,361,529,841,961,1369,1681,1849,2041,2209,
  2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,
  5329,5569,6169,6241,6889,7561,7681,7921,8089,8761] →
  ¬ (p%9=7 ∧ (p%11=2 ∨ p%11=6)) →
  ¬ (p%16=9 ∧ (p%23=5 ∨ p%23=14)) →
  p%13 ∉ [5,6,11] →
  p%17 ∉ [10,11,12,14] →
  p%19 ∉ [8,12,14,15,18] →
  p%23 ∉ [7,10,11,15,17,19,20,21,22] →
  p%29 ∉ [14,18,19,21,26,27] →
  p%31 ∉ [15,22,23,24,27,29,30] →
  p%37 ∉ [18,22,29,35] →
  p%41 ∉ [26,27,30,34,35,38] →
  p%43 ∉ [20,28,32,39,42] →
  p%47 ∉ [11,15,20,22,23,31,35,39,40,41,43,44,45,46] →
  (∀ q : ℕ, (q∣(p+3)/4 ∨ q∣(3*p+1)/4) → q%3≠2) →
  (∀ q : ℕ, (q∣(p+7)/8 ∨ q∣(7*p+1)/8) → q%7 ∉ [3,5,6]) →
  (∀ q : ℕ, (q∣p+1 ∨ q∣4*p+1) → q%4≠3) →
  (∀ q : ℕ, (q∣p+2 ∨ q∣2*p+1 ∨ q∣8*p+1) → q%8≠5 ∧ q%8≠7) →
  (∀ r a : ℕ, r%4 = 3 → r ≤ 15 → (p+r=4*a ∨ r*p+1=4*a) →
    2*(a.divisors.image fun d => d%r).card ≤ r.totient) →
  (∀ r m : ℕ, r ∈ [11,23] → (p+r=(r+1)*m ∨ r*p+1=(r+1)*m) →
    (∀ q : ℕ, q.Prime → q∣m → q%r ∈ (if r=11 then [1,3,4,5,9] else [1,2,3,4,6,8,9,12,13,16,18])) ∨
    (∃ q b : ℕ, q.Prime ∧ m=q*b ∧ q%r ∈ (if r=11 then [2,6] else [5,14]) ∧
       ∀ d : ℕ, d∣b → d%r=1 ∨ d%r ∈ (if r=11 then [2,6] else [5,14]))) →
  (∃ r m : ℕ, r ∈ [11,23] ∧ (p+r=(r+1)*m ∨ r*p+1=(r+1)*m) ∧
    ∃ q b : ℕ, q.Prime ∧ m=q*b ∧ q%r ∈ (if r=11 then [2,6] else [5,14]) ∧
       ∀ d : ℕ, d∣b → d%r=1 ∨ d%r ∈ (if r=11 then [2,6] else [5,14])) →
  (∃ r a : ℕ, r%4 = 3 ∧ r < p ∧ (p+r=4*a ∨ r*p+1=4*a) ∧
    r.totient < 2*(a.divisors.image fun d => d%r).card) ∨
  (∃ u c d : ℕ, 0 < u ∧ 0 < c ∧ d ∣ c*p+u ∧ 4*u*c ∣ d+1) ∨
  (∃ r a d : ℕ, 0 < r ∧ r < p ∧ p+r=4*a ∧ d ∣ a^2 ∧ r ∣ 4*d+1)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2_H2_R2.H2 := by
  intro h₁ h₂ p hp hbound hres h9 h16 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47
  have hbig : 23 < p := Nat.lt_trans (by decide) hbound
  have hp2 : 2 < p := Nat.lt_trans (by decide) hbig
  have h24 : p % 24 = 1 := by
    have h : ∀ x ∈ ([1,169,289,361,529,841,961,1369,1681,1849,2041,2209,2521,2641,2689,2809,3361,3481,3529,3721,4321,4489,5041,5161,5329,5569,6169,6241,6889,7561,7681,7921,8089,8761] : List ℕ), x % 24 = 1 := by decide +kernel
    have h' := h _ hres
    rwa [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 9240)] at h'
  by_contra hno
  obtain ⟨b3,b7,b4,b8⟩ := blocked hp hp2 h24 (Nat.lt_trans (by decide) hbig) hno
  have small : ∀ r a : ℕ, r%4 = 3 → r ≤ 15 → (p+r=4*a ∨ r*p+1=4*a) →
      2*(a.divisors.image fun d => d%r).card ≤ r.totient :=
    fun r a hr hle ha => few_classes hp hp2 hno r a hr
      (Nat.lt_trans (Nat.lt_of_le_of_lt hle (by decide : 15 < 23)) hbig) ha
  have pr := profiles hp hbig hno
  have hits :
    (∃ r a : ℕ, r%4 = 3 ∧ r < p ∧ (p+r=4*a ∨ r*p+1=4*a) ∧
      r.totient < 2*(a.divisors.image fun d => d%r).card) ∨
    (∃ u c d : ℕ, 0 < u ∧ 0 < c ∧ d ∣ c*p+u ∧ 4*u*c ∣ d+1) ∨
    (∃ r a d : ℕ, 0 < r ∧ r < p ∧ p+r=4*a ∧ d ∣ a^2 ∧ r ∣ 4*d+1) := by
    by_cases h : ∀ r m : ℕ, r ∈ [11,23] → (p+r=(r+1)*m ∨ r*p+1=(r+1)*m) →
      ∀ q : ℕ, q.Prime → q∣m → q%r ∈ (if r=11 then [1,3,4,5,9] else [1,2,3,4,6,8,9,12,13,16,18])
    · exact h₁ p hp hbound hres h9 h16 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 b3 b7 b4 b8 small h
    · apply h₂ p hp hbound hres h9 h16 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 b3 b7 b4 b8 small pr
      push Not at h
      obtain ⟨r,m,hr,hm,h⟩ := h
      refine ⟨r,m,hr,hm,Or.resolve_left (pr r m hr hm) ?_⟩
      intro he
      obtain ⟨q,hq,hqm,hbad⟩ := h
      exact hbad (he q hq hqm)
  rcases hits with ⟨r,a,hr,hrp,ha,hd⟩ | ⟨u,c,d,hu,hc,hd,hw⟩ | ⟨r,a,d,hr,hrp,ha,hd,hdiv⟩
  · exact hd.not_ge (few_classes hp hp2 hno r a hr hrp ha)
  · exact hno (plus_linear hp hp2 hu hc h24 hd hw)
  · exact hno (shift_square hr hrp ha (shift_coprime hp hr hrp ha) hd (Or.inr hdiv))

end OMA.R_Erdos242_erdos_242_R2_H2_R2_H2_R2
