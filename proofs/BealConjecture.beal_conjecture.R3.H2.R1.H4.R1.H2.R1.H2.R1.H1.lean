-- Credit: @Qwert-ly
import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H2_R1

namespace QuarticCube

-- The same fourth-power extraction as in the parent square descent.
private theorem coprime_mul_eq_fourth {u v w : ℕ} (hcop : u.Coprime v) (hmul : u * v = w ^ 4) :
    ∃ r s : ℕ, u = r ^ 4 ∧ v = s ^ 4 ∧ r.Coprime s := by
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm v u).trans hmul)
  refine ⟨r, s, hr, hs, ?_⟩
  rw [hr, hs] at hcop
  exact (hcop.coprime_dvd_left (dvd_pow_self r (by decide : 4 ≠ 0))).coprime_dvd_right
    (dvd_pow_self s (by decide : 4 ≠ 0))

private theorem strip_three {p q z : ℕ} (hc : p.Coprime q) (hm : p * q = 3 * z ^ 4)
    (hq : 3 ∣ q) :
    ∃ a b : ℕ, p = a ^ 4 ∧ q = 3 * b ^ 4 ∧ a.Coprime b ∧ a * b = z := by
  obtain ⟨r, rfl⟩ := hq
  have h : p * r = z ^ 4 := by
    rw [mul_left_comm] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hm
  obtain ⟨a, b, ha, hb, hab⟩ :=
    coprime_mul_eq_fourth (hc.coprime_dvd_right (dvd_mul_left r 3)) h
  refine ⟨a, b, ha, by rw [hb], hab, (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp ?_⟩
  rw [mul_pow, ← ha, ← hb, h]

private theorem split_three {p q z : ℕ} (hc : p.Coprime q) (hm : p * q = 3 * z ^ 4) :
    ∃ a b : ℕ, a.Coprime b ∧ a * b = z ∧
      ((p = a ^ 4 ∧ q = 3 * b ^ 4) ∨ (q = a ^ 4 ∧ p = 3 * b ^ 4)) := by
  have hd : 3 ∣ p * q := hm.symm ▸ dvd_mul_right 3 (z ^ 4)
  rcases Nat.prime_three.dvd_mul.mp hd with hp | hq
  · obtain ⟨a, b, ha, hb, hab, hz⟩ := strip_three hc.symm ((mul_comm q p).trans hm) hp
    exact ⟨a, b, hab, hz, Or.inr ⟨ha, hb⟩⟩
  · obtain ⟨a, b, ha, hb, hab, hz⟩ := strip_three hc hm hq
    exact ⟨a, b, hab, hz, Or.inl ⟨ha, hb⟩⟩

-- Take the two half-factors without ever subtracting in a polynomial identity.
private theorem halves {x y k : ℕ} (hx : Odd x) (hc : x.Coprime y)
    (hk : 0 < k) (he : x ^ 2 = y ^ 2 + 4 * k) :
    ∃ p q : ℕ, x = p + q ∧ p = y + q ∧ p.Coprime q ∧ p * q = k := by
  have hy : Odd y := by
    have h : Odd (y ^ 2 + 4 * k) := by rw [← he]; exact hx.pow
    exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
      ((Nat.odd_add.mp h).mpr ((by decide : Even (4 : ℕ)).mul_right k))
  have hlt : y < x := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  let q := (x - y) / 2
  have hsum : x = y + q + q := by
    have h₁ := Nat.odd_iff.mp hx
    have h₂ := Nat.odd_iff.mp hy
    omega
  refine ⟨y + q, q, hsum, rfl, ?_, ?_⟩
  · apply Nat.coprime_add_self_left.mpr
    have h : (y + q + q).Coprime y := by rw [← hsum]; exact hc
    rw [add_assoc, Nat.coprime_self_add_left] at h
    exact (h.coprime_dvd_left (dvd_add (dvd_refl q) (dvd_refl q))).symm
  · have hid : x ^ 2 = y ^ 2 + 4 * ((y + q) * q) := by
      calc
        x ^ 2 = (y + q + q) ^ 2 := congrArg (· ^ 2) hsum
        _ = y ^ 2 + 4 * ((y + q) * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (Nat.add_left_cancel (hid.symm.trans he))

private theorem odd_square_four {a : ℕ} (ha : Odd a) : (a : ZMod 4) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ := ha.exists_bit1
  push_cast
  exact (by decide : ∀ x : ZMod 4, (2 * x + 1) ^ 2 = 1) _

private theorem odd_square_eight {a : ℤ} (ha : Odd a) : (a : ZMod 8) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ := ha.exists_bit1
  push_cast
  exact (by decide : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1) _

private theorem odd_fourth_eight {a : ℕ} (ha : Odd a) : (a : ZMod 8) ^ 4 = 1 := by
  obtain ⟨m, rfl⟩ := ha.exists_bit1
  push_cast
  exact (by decide : ∀ x : ZMod 8, (2 * x + 1) ^ 4 = 1) _

-- In the first factorization, put the odd factor first and remove the four.
private theorem first_factors {s p q h : ℕ} (hs : Odd s) (hp : Odd p)
    (hc : p.Coprime q) (hsum : s ^ 2 = p + q) (hm : p * q = 12 * h ^ 4) :
    ∃ a b : ℕ, s.Coprime (a ^ 2) ∧ a * b = h ∧ s ^ 2 = (a ^ 2) ^ 2 + 4 * (3 * b ^ 4) := by
  have h4 : Nat.Coprime 4 p := (Nat.coprime_two_left.mpr hp).pow_left 2
  have hd : 4 ∣ q := by
    apply h4.dvd_of_dvd_mul_left
    rw [hm]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 12) _
  obtain ⟨r, rfl⟩ := hd
  have hr : p * r = 3 * h ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * (p * r) = p * (4 * r) := mul_left_comm _ _ _
      _ = 12 * h ^ 4 := hm
      _ = 4 * (3 * h ^ 4) := by ring
  obtain ⟨a, b, _, hab, hcase⟩ := split_three (hc.coprime_dvd_right (dvd_mul_left r 4)) hr
  rcases hcase with ⟨ha, hb⟩ | ⟨_, hb⟩
  · have hsp : (s ^ 2).Coprime p := by
      rw [hsum, Nat.coprime_self_add_left]
      exact hc.symm
    have ha2 : a ^ 2 ∣ p := by
      rw [ha]
      exact pow_dvd_pow a (by decide : 2 ≤ 4)
    refine ⟨a, b, (hsp.coprime_dvd_left (dvd_pow_self s (by decide : 2 ≠ 0))).coprime_dvd_right
      ha2, hab, ?_⟩
    rw [hsum, ha, hb]
    ring
  · rw [hb] at hsum
    have e := congrArg (fun n : ℕ => (n : ZMod 4)) hsum
    push_cast at e
    rw [odd_square_four hs, show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero] at e
    exact False.elim ((by decide : ∀ x : ZMod 4, 1 ≠ 3 * x ^ 4) _ e)

private theorem first_step {s t w : ℕ} (ht : 0 < t) (hs : Odd s) (ht2 : Even t)
    (hc : s.Coprime t) (h3 : s.Coprime 3) (he : s ^ 4 = w ^ 2 + 3 * t ^ 4) :
    ∃ a b : ℕ, s.Coprime (a ^ 2) ∧ 0 < b ∧ b < t ∧
      s ^ 2 = (a ^ 2) ^ 2 + 4 * (3 * b ^ 4) := by
  have hsw : (s ^ 2).Coprime w := by
    have h : (s ^ 4).Coprime (3 * t ^ 4) := (h3.mul_right (hc.pow_right 4)).pow_left 4
    rw [he, Nat.coprime_add_self_left] at h
    have h' : (s ^ 4).Coprime (w ^ 2) := by
      rw [he, Nat.coprime_self_add_left]
      exact h.symm
    exact (h'.coprime_dvd_left (pow_dvd_pow s (by decide : 2 ≤ 4))).coprime_dvd_right
      (dvd_pow_self w (by decide : 2 ≠ 0))
  obtain ⟨h, rfl⟩ := ht2.two_dvd
  have hh : 0 < h := Nat.pos_of_mul_pos_left ht
  have hlt : h < 2 * h := by rw [two_mul]; exact Nat.lt_add_of_pos_right hh
  have e : (s ^ 2) ^ 2 = w ^ 2 + 4 * (12 * h ^ 4) := by
    rw [show (s ^ 2) ^ 2 = s ^ 4 by ring, he]
    ring
  obtain ⟨p, q, hsum, _, hpq, hm⟩ := halves hs.pow hsw (by positivity) e
  have ho : Odd (p + q) := by rw [← hsum]; exact hs.pow
  have hf : ∃ a b : ℕ, s.Coprime (a ^ 2) ∧ a * b = h ∧
      s ^ 2 = (a ^ 2) ^ 2 + 4 * (3 * b ^ 4) := by
    by_cases hp : Odd p
    · exact first_factors hs hp hpq hsum hm
    · have hq := (Nat.odd_add'.mp ho).mpr (Nat.not_odd_iff_even.mp hp)
      exact first_factors hs hq hpq.symm (hsum.trans (add_comm p q)) ((mul_comm q p).trans hm)
  obtain ⟨a, b, hsa, hab, heq⟩ := hf
  have hp : 0 < a * b := hab.symm ▸ hh
  refine ⟨a, b, hsa, Nat.pos_of_mul_pos_left hp, ?_, heq⟩
  exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left b (Nat.pos_of_mul_pos_right hp)).trans_eq hab)
    hlt

-- The reversed allocation of the three forces both fourth roots to be multiples of three.
private theorem reversed_three {a c d : ℕ} (hc : c.Coprime d)
    (he : 3 * c ^ 4 = a ^ 2 + d ^ 4) : False := by
  have e := congrArg (fun n : ℕ => (n : ZMod 3)) he
  push_cast at e
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at e
  have h := (by decide : ∀ x y : ZMod 3, 0 = x ^ 2 + y ^ 4 → x = 0 ∧ y = 0) _ _ e
  have ha := (ZMod.natCast_eq_zero_iff a 3).mp h.1
  have hd := (ZMod.natCast_eq_zero_iff d 3).mp h.2
  have h9 : 3 * 3 ∣ 3 * c ^ 4 := by
    rw [he]
    apply dvd_add
    · rw [sq]
      exact mul_dvd_mul ha ha
    · exact (show 3 * 3 ∣ d ^ 2 by rw [sq]; exact mul_dvd_mul hd hd).trans
        (pow_dvd_pow d (by decide : 2 ≤ 4))
  have h3 := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h9)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h3 hd hc

private theorem next_even {a c d : ℕ} (he : c ^ 4 = a ^ 2 + 3 * d ^ 4) : Even d := by
  by_contra hn
  have e := congrArg (fun n : ℕ => (n : ZMod 8)) he
  push_cast at e
  rw [odd_fourth_eight (Nat.not_even_iff_odd.mp hn), mul_one] at e
  have h : ∀ x : ZMod 8, x ^ 4 = 0 ∨ x ^ 4 = 1 := by decide
  rcases h (c : ZMod 8) with hc | hc
  · rw [hc] at e
    exact (by decide : ∀ y : ZMod 8, 0 ≠ y ^ 2 + 3) _ e
  · rw [hc] at e
    exact (by decide : ∀ y : ZMod 8, 1 ≠ y ^ 2 + 3) _ e

private theorem descent (t : ℕ) :
    ∀ s w : ℕ, 0 < t → Odd s → Even t → s.Coprime t → s.Coprime 3 →
      s ^ 4 = w ^ 2 + 3 * t ^ 4 → False := by
  refine Nat.strong_induction_on
    (p := fun t => ∀ s w : ℕ, 0 < t → Odd s → Even t → s.Coprime t → s.Coprime 3 →
      s ^ 4 = w ^ 2 + 3 * t ^ 4 → False) t ?_
  intro t ih s w ht hs ht2 hc h3 he
  obtain ⟨a, b, hsa, hb, hbt, heq⟩ := first_step ht hs ht2 hc h3 he
  obtain ⟨p, q, hsum, hp, hpq, hm⟩ := halves hs hsa (by positivity) heq
  obtain ⟨c, d, hcd, hmul, hcase⟩ := split_three hpq hm
  rcases hcase with ⟨hpc, hqd⟩ | ⟨hqc, hpd⟩
  · rw [hpc, hqd] at hp hsum
    have hpos : 0 < c * d := hmul.symm ▸ hb
    have hdt := lt_of_le_of_lt
      ((Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right hpos)).trans_eq hmul) hbt
    have hd := next_even hp
    have ho := Nat.coprime_two_right.mp (hcd.coprime_dvd_right hd.two_dvd)
    have hc3 : c.Coprime 3 := by
      rw [hsum, Nat.coprime_add_mul_left_left] at h3
      exact h3.coprime_dvd_left (dvd_pow_self c (by decide : 4 ≠ 0))
    exact ih d hdt c a (Nat.pos_of_mul_pos_left hpos) ho hd hcd hc3 hp
  · rw [hqc, hpd] at hp
    exact reversed_three hcd.symm hp

-- A Gaussian unit is itself a cube, since its fourth power is one.
private theorem unit_fourth (z : GaussianInt) (hz : IsUnit z) : z ^ 4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hz
  obtain ⟨x, y⟩ := z
  change x * x - (-1) * y * y = 1 at hn
  have hxl : -1 ≤ x := by nlinarith only [hn, sq_nonneg y, sq_nonneg (x + 1)]
  have hxu : x ≤ 1 := by nlinarith only [hn, sq_nonneg y, sq_nonneg (x - 1)]
  have hyl : -1 ≤ y := by nlinarith only [hn, sq_nonneg x, sq_nonneg (y + 1)]
  have hyu : y ≤ 1 := by nlinarith only [hn, sq_nonneg x, sq_nonneg (y - 1)]
  revert hn
  interval_cases x <;> interval_cases y <;> decide

private theorem gaussian_cube {g : GaussianInt} {c : ℕ}
    (hc : IsCoprime g (star g)) (hm : g * star g = (c : GaussianInt) ^ 3) :
    ∃ z : GaussianInt, g = z ^ 3 := by
  obtain ⟨d, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hc hm
  have h4 := unit_fourth (e : GaussianInt) e.isUnit
  refine ⟨d * (e : GaussianInt) ^ 3, ?_⟩
  calc
    g = d ^ 3 * (e : GaussianInt) := he.symm
    _ = d ^ 3 * (e : GaussianInt) * ((e : GaussianInt) ^ 4) ^ 2 := by rw [h4, one_pow, mul_one]
    _ = (d * (e : GaussianInt) ^ 3) ^ 3 := by ring

-- The norm is coprime to both two and a. The conjugates sum to twice a squared.
private theorem gaussian_parts {a b c : ℕ} (ha : Odd a) (hb : Even b) (hab : a.Coprime b)
    (he : a ^ 4 + b ^ 4 = c ^ 3) :
    ∃ u v : ℤ, (a : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) ∧
      (b : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
  let g : GaussianInt := ⟨(a : ℤ) ^ 2, (b : ℤ) ^ 2⟩
  have hm : g * star g = (c : GaussianInt) ^ 3 := by
    have hn : Zsqrtd.norm g = (c : ℤ) ^ 3 := by
      change (a : ℤ) ^ 2 * (a : ℤ) ^ 2 - (-1) * (b : ℤ) ^ 2 * (b : ℤ) ^ 2 = _
      calc
        (a : ℤ) ^ 2 * (a : ℤ) ^ 2 - (-1) * (b : ℤ) ^ 2 * (b : ℤ) ^ 2 =
            (a : ℤ) ^ 4 + (b : ℤ) ^ 4 := by ring
        _ = (c : ℤ) ^ 3 := by exact_mod_cast he
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_pow, Int.cast_natCast]
  have hsum : g + star g = 2 * ((a ^ 2 : ℕ) : GaussianInt) := by
    rw [two_mul]
    apply Zsqrtd.ext
    · change (a : ℤ) ^ 2 + (a : ℤ) ^ 2 = ((a ^ 2 : ℕ) : ℤ) + ((a ^ 2 : ℕ) : ℤ)
      rw [Nat.cast_pow]
    · change (b : ℤ) ^ 2 + -((b : ℤ) ^ 2) = 0 + 0
      rw [add_neg_cancel, add_zero]
  have h2 : (c ^ 3).Coprime 2 := by
    rw [← he, Nat.coprime_two_right]
    exact (hb.pow_of_ne_zero (by decide : 4 ≠ 0)).odd_add ha.pow
  have hca : (c ^ 3).Coprime a := by
    rw [← he, show a ^ 4 = a * a ^ 3 by ring, Nat.coprime_mul_left_add_left]
    exact hab.symm.pow_left 4
  have hnorm : IsCoprime (g * star g) (2 * ((a ^ 2 : ℕ) : GaussianInt)) := by
    have h := (h2.mul_right (hca.pow_right 2)).cast (R := GaussianInt)
    rw [hm]
    push_cast at h ⊢
    exact h
  have hc : IsCoprime g (star g) := by
    have h : IsCoprime g (g * 1 + star g) := by
      rw [mul_one, hsum]
      exact hnorm.of_mul_left_left
    exact h.of_mul_add_left_right
  obtain ⟨z, hz⟩ := gaussian_cube hc hm
  rw [show z ^ 3 = z * z * z by ring] at hz
  refine ⟨z.re, z.im, ?_, ?_⟩
  · have hr := congrArg (fun x : GaussianInt => x.re) hz
    simp only [g, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr
    linear_combination hr
  · have hi := congrArg (fun x : GaussianInt => x.im) hz
    simp only [g, Zsqrtd.re_mul, Zsqrtd.im_mul] at hi
    linear_combination hi

private theorem cube_parity {a b u v : ℤ} (ha : Odd a) (hb : Even b)
    (ea : a ^ 2 = u * (u ^ 2 - 3 * v ^ 2)) (eb : b ^ 2 = v * (3 * u ^ 2 - v ^ 2)) :
    Odd u ∧ 4 ∣ v := by
  have h : Odd (u * (u ^ 2 - 3 * v ^ 2)) := by rw [← ea]; exact ha.pow
  obtain ⟨hu, hf⟩ := Int.odd_mul.mp h
  have hv : Even (v ^ 2) := by
    have he := (Int.odd_sub.mp hf).mp hu.pow
    by_contra hn
    exact (Int.not_even_iff_odd.mpr
      ((by decide : Odd (3 : ℤ)).mul (Int.not_even_iff_odd.mp hn))) he
  have hg : Odd (3 * u ^ 2 - v ^ 2) :=
    ((by decide : Odd (3 : ℤ)).mul hu.pow).sub_even hv
  have hc : IsCoprime (2 : ℤ) (3 * u ^ 2 - v ^ 2) := Int.isCoprime_two_left.mpr hg
  have h4 : IsCoprime (4 : ℤ) (3 * u ^ 2 - v ^ 2) :=
    show IsCoprime ((2 : ℤ) ^ 2) _ from hc.pow_left
  refine ⟨hu, h4.dvd_of_dvd_mul_right ?_⟩
  rw [← eb, sq]
  exact mul_dvd_mul hb.two_dvd hb.two_dvd

private theorem fourth_multiple_square {v : ℤ} (hv : 4 ∣ v) : (v : ZMod 8) ^ 2 = 0 := by
  obtain ⟨k, rfl⟩ := hv
  push_cast
  rw [mul_pow, show (4 : ZMod 8) ^ 2 = 0 by decide, zero_mul]

-- Otherwise the imaginary cofactor would be a signed square congruent to three mod eight.
private theorem three_dvd_im {b u v : ℤ} (hu : Odd u) (hv : 4 ∣ v) (hc : IsCoprime u v)
    (eb : b ^ 2 = v * (3 * u ^ 2 - v ^ 2)) : 3 ∣ v := by
  by_contra hn
  have h3 := Int.prime_three.coprime_iff_not_dvd.mpr hn
  have hf : IsCoprime (3 * u ^ 2 - v ^ 2) v := by
    rw [sq v, IsCoprime.sub_mul_left_left_iff]
    exact h3.mul_left hc.pow_left
  obtain ⟨x, hx⟩ := Int.sq_of_isCoprime hf ((mul_comm _ v).trans eb.symm)
  have h : ((3 * u ^ 2 - v ^ 2 : ℤ) : ZMod 8) = 3 := by
    push_cast
    rw [odd_square_eight hu, fourth_multiple_square hv, mul_one, sub_zero]
  rcases hx with hx | hx
  · rw [hx, Int.cast_pow] at h
    exact (by decide : ∀ y : ZMod 8, y ^ 2 ≠ 3) _ h
  · rw [hx, Int.cast_neg, Int.cast_pow] at h
    exact (by decide : ∀ y : ZMod 8, -(y ^ 2) ≠ 3) _ h

private theorem cancel_nine {b u d : ℤ} (eb : b ^ 2 = 3 * d * (3 * u ^ 2 - (3 * d) ^ 2)) :
    ∃ k : ℤ, d * (u ^ 2 - 3 * d ^ 2) = k ^ 2 := by
  have hb : 3 ∣ b := Int.prime_three.dvd_of_dvd_pow (n := 2) (by
    rw [eb]
    exact dvd_mul_of_dvd_left (dvd_mul_right 3 d) _)
  obtain ⟨k, rfl⟩ := hb
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
  linear_combination eb.symm

private theorem abs_square {x y z : ℤ} (hc : IsCoprime x y) (he : x * y = z ^ 2) :
    ∃ s : ℕ, x.natAbs = s ^ 2 := by
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  exact exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (Int.isCoprime_iff_nat_coprime.mp hc).gcd_eq_one) h

private theorem positive_square {u d k : ℤ} (hu : Odd u) (hd : 4 ∣ d)
    (hc : IsCoprime d (u ^ 2 - 3 * d ^ 2)) (he : d * (u ^ 2 - 3 * d ^ 2) = k ^ 2) :
    ∃ w : ℤ, u ^ 2 - 3 * d ^ 2 = w ^ 2 := by
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm _ d).trans he)
  rcases hw with hw | hw
  · exact ⟨w, hw⟩
  · have h := congrArg (fun x : ℤ => (x : ZMod 8)) hw
    push_cast at h
    rw [odd_square_eight hu, fourth_multiple_square hd, mul_zero, sub_zero] at h
    exact False.elim ((by decide : ∀ y : ZMod 8, 1 ≠ -(y ^ 2)) _ h)

private theorem descend_roots {u d w : ℤ} {s t : ℕ} (hu : Odd u) (hd : 4 ∣ d)
    (hd0 : d ≠ 0) (hc : IsCoprime u (3 * d)) (hs : u.natAbs = s ^ 2)
    (ht : d.natAbs = t ^ 2) (hw : u ^ 2 - 3 * d ^ 2 = w ^ 2) : False := by
  have hst := Int.isCoprime_iff_nat_coprime.mp hc.of_mul_right_right
  have hs3 : u.natAbs.Coprime 3 := Int.isCoprime_iff_nat_coprime.mp hc.of_mul_right_left
  rw [hs, ht] at hst
  rw [hs] at hs3
  have ds := dvd_pow_self s (by decide : 2 ≠ 0)
  have dt := dvd_pow_self t (by decide : 2 ≠ 0)
  have ho : Odd (s ^ 2) := hs ▸ hu.natAbs
  have he : Even (t ^ 2) := by
    rw [← ht, Int.natAbs_even, even_iff_two_dvd]
    exact dvd_trans (by decide : (2 : ℤ) ∣ 4) hd
  have ht0 : 0 < t := by
    have hpos : 0 < t ^ 2 := ht ▸ (Int.natAbs_pos.mpr hd0)
    exact Nat.pos_of_dvd_of_pos dt hpos
  refine descent t s w.natAbs ht0 ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ho)
    (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow he.two_dvd))
    ((hst.coprime_dvd_left ds).coprime_dvd_right dt) (hs3.coprime_dvd_left ds) ?_
  have e : (s : ℤ) ^ 4 = (w.natAbs : ℤ) ^ 2 + 3 * (t : ℤ) ^ 4 := by
    have es := Int.natAbs_pow_two u
    have et := Int.natAbs_pow_two d
    rw [hs, Nat.cast_pow] at es
    rw [ht, Nat.cast_pow] at et
    rw [Int.natAbs_pow_two w]
    linear_combination es + hw - 3 * et
  exact_mod_cast e

private theorem primitive_parts {a b u v : ℤ} (hb0 : b ≠ 0) (ha : Odd a) (hb : Even b)
    (hab : IsCoprime a b) (ea : a ^ 2 = u * (u ^ 2 - 3 * v ^ 2))
    (eb : b ^ 2 = v * (3 * u ^ 2 - v ^ 2)) : False := by
  have hc : IsCoprime u v := by
    have h : IsCoprime (a ^ 2) (b ^ 2) := hab.pow
    rw [ea, eb] at h
    exact h.of_mul_left_left.of_mul_right_left
  obtain ⟨hu, hv⟩ := cube_parity ha hb ea eb
  obtain ⟨d, rfl⟩ := three_dvd_im hu hv hc eb
  have hd : 4 ∣ d := (by decide : IsCoprime (4 : ℤ) 3).dvd_of_dvd_mul_left hv
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at eb
    exact (pow_ne_zero 2 hb0) eb
  have hcu : IsCoprime u (u ^ 2 - 3 * (3 * d) ^ 2) := by
    rw [sq u, IsCoprime.mul_sub_left_right_iff]
    exact hc.of_mul_right_left.mul_right hc.pow_right
  have hcd : IsCoprime d (u ^ 2 - 3 * d ^ 2) := by
    rw [show 3 * d ^ 2 = d * (3 * d) by ring, IsCoprime.sub_mul_left_right_iff]
    exact hc.of_mul_right_right.symm.pow_right
  obtain ⟨k, hk⟩ := cancel_nine eb
  obtain ⟨s, hs⟩ := abs_square hcu ea.symm
  obtain ⟨t, ht⟩ := abs_square hcd hk
  obtain ⟨w, hw⟩ := positive_square hu hd hcd hk
  exact descend_roots hu hd hd0 hc hs ht hw

private theorem ordered_case {a b c : ℕ} (hb0 : 0 < b) (ha : Odd a) (hb : Even b)
    (hab : a.Coprime b) (he : a ^ 4 + b ^ 4 = c ^ 3) : False := by
  obtain ⟨u, v, ea, eb⟩ := gaussian_parts ha hb hab he
  exact primitive_parts (by exact_mod_cast hb0.ne') ((Int.odd_coe_nat a).mpr ha)
    ((Int.even_coe_nat b).mpr hb) hab.isCoprime ea eb

private theorem odd_fourth_four {a : ℕ} (ha : Odd a) : (a : ZMod 4) ^ 4 = 1 := by
  rw [show (a : ZMod 4) ^ 4 = ((a : ZMod 4) ^ 2) ^ 2 by ring, odd_square_four ha, one_pow]

private theorem primitive_quartics {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (he : a ^ 4 + b ^ 4 = c ^ 3) : False := by
  by_cases ha2 : Even a
  · by_cases hb2 : Even b
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ha2.two_dvd hb2.two_dvd hab
    · exact ordered_case ha (Nat.not_even_iff_odd.mp hb2) ha2 hab.symm
        ((add_comm (b ^ 4) (a ^ 4)).trans he)
  · have hao := Nat.not_even_iff_odd.mp ha2
    by_cases hb2 : Even b
    · exact ordered_case hb hao hb2 hab he
    · have e := congrArg (fun n : ℕ => (n : ZMod 4)) he
      push_cast at e
      rw [odd_fourth_four hao, odd_fourth_four (Nat.not_even_iff_odd.mp hb2)] at e
      exact (by decide : ∀ z : ZMod 4, 1 + 1 ≠ z ^ 3) _ e

end QuarticCube

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro a b c ha hb hab he
  exact QuarticCube.primitive_quartics ha hb hab he
