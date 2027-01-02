import OMAStatements.S_mo_248604
import Mathlib

/-!
# OEIS A276175 is integer-only (MathOverflow 248604)

`a 0 = a 1 = a 2 = a 3 = 1`, `a (n+4) = (a (n+3)+1) (a (n+2)+1) (a (n+1)+1) / a n`.

Two independent parts.

* Odd primes. With `b (n+4) b n = b (n+1) b (n+2) b (n+3) + 1`, `b 0 .. b 3 = 1/2, 4, 1/2, 1/2`
  one has `a n = b n * b (n+1) * b (n+2)`, and `b` satisfies a recurrence of order 8 that is a
  polynomial with integer coefficients (`poly8`). Hence `b n` and `a n` lie in `ℤ[1/2]`.
* The prime 2. Call a rational 2-integral if its denominator is odd. The set of windows
  `(x0, x1, x2, x3)` with `x0, x3` 2-adic units and `x1 ≡ x2 ≡ 1 (mod 4)` is mapped into itself by
  11 steps of the recurrence, and the 7 terms in between are 2-integral (`step11`). This is a
  purely algebraic computation with explicit witnesses; no case analysis and no computation.

A rational that is in `ℤ[1/2]` and has odd denominator is an integer.
-/

section

open OMA.S_mo_248604

/-- Rationals whose denominator has a property closed under divisors of products. -/
private def sub (P : ℕ → Prop) (h1 : P 1) (hm : ∀ {a b c}, P a → P b → c ∣ a * b → P c) :
    Subring ℚ where
  carrier := {x | P x.den}
  mul_mem' h k := hm h k (Rat.mul_den_dvd _ _)
  add_mem' h k := hm h k (Rat.add_den_dvd _ _)
  one_mem' := h1
  zero_mem' := h1
  neg_mem' := id

/-- 2-integral rationals: odd denominator. -/
private def R : Subring ℚ := sub Odd odd_one fun h k l => (h.mul k).of_dvd_nat l

/-- The ring `ℤ[1/2]`. -/
private def Z : Subring ℚ := sub (fun d => ∃ k, d ∣ 2 ^ k) ⟨0, one_dvd _⟩
  fun ⟨j, h⟩ ⟨k, h'⟩ l => ⟨j + k, pow_add (2 : ℕ) j k ▸ l.trans (mul_dvd_mul h h')⟩

/-- 2-adic units. -/
private def U (x : ℚ) : Prop := ∃ r ∈ R, x = 1 + 2 * r

/-- 2-integral and congruent to 1 modulo 4. -/
private def M (x : ℚ) : Prop := ∃ r ∈ R, x = 1 + 4 * r

private theorem U_R {x : ℚ} : U x → x ∈ R := by
  rintro ⟨r, hr, rfl⟩
  aesop

private theorem U_mul {x y : ℚ} : U x → U y → U (x * y) := by
  rintro ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
  exact ⟨r + s + 2 * r * s, by aesop, by ring⟩

private theorem U_inv {x : ℚ} : U x → ∃ t, U t ∧ x * t = 1 := by
  rintro ⟨r, hr, rfl⟩
  have hd : Odd ((r.den : ℤ) + 2 * r.num) := ((Int.odd_coe_nat _).2 hr).add_even (even_two_mul _)
  have e : 1 + 2 * r = Rat.divInt ((r.den : ℤ) + 2 * r.num) r.den := by
    rw [← Rat.intCast_div_eq_divInt]
    push_cast
    rw [add_div, mul_div_assoc, r.num_div_den, div_self (by simp)]
  have m : (1 + 2 * r)⁻¹ ∈ R := by
    rw [e, Rat.inv_divInt]
    exact (Int.natAbs_odd.2 hd).of_dvd_nat (Int.natAbs_dvd_natAbs.2 (Rat.den_dvd _ _))
  have h0 : 1 + 2 * r ≠ 0 := by
    rw [e, Rat.divInt_ne_zero (by simp)]
    rintro h
    simp [h] at hd
  exact ⟨_, ⟨-r * (1 + 2 * r)⁻¹, mul_mem (neg_mem hr) m, by linear_combination mul_inv_cancel₀ h0⟩,
    mul_inv_cancel₀ h0⟩

private theorem U_of {x y z : ℚ} (hy : U y) (hz : U z) (h : x * y = z) : U x := by
  obtain ⟨t, ht, e⟩ := U_inv hy
  rw [show x = z * t by linear_combination t * h - x * e]
  exact U_mul hz ht

/-- Solving `x * y = 2 * d * z` with units `y`, `z`. -/
private theorem key {y z : ℚ} (x d : ℚ) (hy : U y) (hz : U z) (hd : d ∈ R) (h : x * y = 2 * d * z) :
    ∃ w ∈ R, U w ∧ w * y = z ∧ x = 2 * d * w ∧ U (x + 1) ∧ x ∈ R := by
  obtain ⟨t, ht, e⟩ := U_inv hy
  have hw := U_mul hz ht
  have m := U_R hw
  have e' : x = 2 * d * (z * t) := by linear_combination t * h - x * e
  exact ⟨_, m, hw, by linear_combination z * e, e', ⟨d * (z * t), mul_mem hd m, by rw [e']; ring⟩,
    by rw [e']; aesop⟩

private theorem M_of {x u P : ℚ} (hu : U u) (hP : P ∈ R) (h : x * u = u + 4 * P) : M x := by
  obtain ⟨t, ht, e⟩ := U_inv hu
  exact ⟨P * t, mul_mem hP (U_R ht), by linear_combination t * h - (x - 1) * e⟩

/-! ## The auxiliary sequence and the odd primes -/

private def bq : ℕ → ℚ
  | 0 | 2 | 3 => 1 / 2
  | 1 => 4
  | n + 4 => (bq (n + 3) * bq (n + 2) * bq (n + 1) + 1) / bq n

private theorem bq_pos : ∀ n, 0 < bq n
  | 0 | 1 | 2 | 3 => by norm_num [bq]
  | n + 4 => by
    have := bq_pos n
    have := bq_pos (n + 1)
    have := bq_pos (n + 2)
    have := bq_pos (n + 3)
    rw [bq]
    positivity

private theorem bq_rel (n : ℕ) : bq (n + 4) * bq n = bq (n + 1) * bq (n + 2) * bq (n + 3) + 1 :=
  (div_mul_cancel₀ _ (bq_pos n).ne').trans (by ring)

private theorem a_pos : ∀ n, 0 < a n
  | 0 | 1 | 2 | 3 => by norm_num [a]
  | n + 4 => by
    have := a_pos n
    have := a_pos (n + 1)
    have := a_pos (n + 2)
    have := a_pos (n + 3)
    rw [a]
    positivity

private theorem a_rel (n : ℕ) :
    a (n + 4) * a n = (a (n + 1) + 1) * (a (n + 2) + 1) * (a (n + 3) + 1) :=
  (div_mul_cancel₀ _ (a_pos n).ne').trans (by ring)

private theorem a_eq : ∀ n, a n = bq n * bq (n + 1) * bq (n + 2)
  | 0 | 1 | 2 | 3 => by norm_num [a, bq]
  | n + 4 => by
    apply mul_right_cancel₀ (a_pos n).ne'
    rw [a_rel, a_eq n, a_eq (n + 1), a_eq (n + 2), a_eq (n + 3), ← bq_rel n, ← bq_rel (n + 1),
      ← bq_rel (n + 2)]
    ring

/-- The order 4 rational recurrence implies a polynomial recurrence of order 8. -/
private theorem poly8 {ym4 ym3 ym2 ym1 y0 y1 y2 y3 y4 : ℚ} (hy0 : y0 ≠ 0)
    (hm4 : y0 * ym4 = ym3 * ym2 * ym1 + 1) (hm3 : y1 * ym3 = ym2 * ym1 * y0 + 1)
    (hm2 : y2 * ym2 = ym1 * y0 * y1 + 1) (hm1 : y3 * ym1 = y0 * y1 * y2 + 1)
    (h0 : y4 * y0 = y1 * y2 * y3 + 1) :
    y4 = ym4 * y1 * y2 * y3 - (ym2 * ym1 + (1 + y0 * ym2 * ym1) *
      (ym1 * y1 + (1 + y0 * ym1 * y1) * y1 * y2)) := by
  apply mul_left_cancel₀ hy0
  linear_combination h0 - (y1 * y2 * y3) * hm4 - ((y2 * ym2) * (y3 * ym1)) * hm3
    - ((ym2 * ym1 * y0 + 1) * (y3 * ym1)) * hm2
    - ((ym2 * ym1 * y0 + 1) * (ym1 * y0 * y1 + 1)) * hm1

private theorem bq_Z (n : ℕ) : bq n ∈ Z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 8 with h | h
    · have half : (1 / 2 : ℚ) ∈ Z := ⟨1, by rw [one_div]; exact (Rat.inv_ofNat_den 2).dvd⟩
      interval_cases n <;> norm_num [bq, half]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [show bq (m + 8) = _ from poly8 (bq_pos (m + 4)).ne' (bq_rel m) (bq_rel (m + 1))
        (bq_rel (m + 2)) (bq_rel (m + 3)) (bq_rel (m + 4))]
      aesop

/-! ## The prime 2 -/

/-- Eleven steps of the recurrence preserve the 2-adic shape `(unit, 1 mod 4, 1 mod 4, unit)`,
and everything in between has odd denominator. -/
private theorem step11 (x : ℕ → ℚ) (hx : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 4) * x n = (x (n + 1) + 1) * (x (n + 2) + 1) * (x (n + 3) + 1))
    (u0 : U (x 0)) (m1 : M (x 1)) (m2 : M (x 2)) (u3 : U (x 3)) :
    (∀ i < 11, x i ∈ R) ∧ U (x 11) ∧ M (x 12) ∧ M (x 13) ∧ U (x 14) := by
  obtain ⟨p, mp, e1⟩ := m1
  obtain ⟨q, mq, e2⟩ := m2
  obtain ⟨s, ms, e3⟩ : ∃ s ∈ R, x 3 = 2 * s - 1 :=
    let ⟨r, hr, e⟩ := u3
    ⟨r + 1, add_mem hr (one_mem _), by rw [e]; ring⟩
  have u1 : U (x 1) := ⟨2 * p, mul_mem (ofNat_mem _ _) mp, by rw [e1]; ring⟩
  have u2 : U (x 2) := ⟨2 * q, mul_mem (ofNat_mem _ _) mq, by rw [e2]; ring⟩
  have uq : U (1 + 2 * q) := ⟨q, mq, rfl⟩
  obtain ⟨w4, m4, uw4, -, e4, v4, r4⟩ := key (x 4) (4 * s) u0 (U_mul ⟨p, mp, rfl⟩ uq) (mul_mem (ofNat_mem _ _) ms)
    (by rw [h 0, e1, e2, e3]; ring)
  obtain ⟨w5, m5, uw5, c5, e5, v5, r5⟩ := key (x 5) (2 * s) u1 (U_mul uq v4) (mul_mem (ofNat_mem _ _) ms)
    (by rw [h 1, e2, e3]; ring)
  obtain ⟨w6, m6, uw6, c6, e6, v6, r6⟩ := key (x 6) s u2 (U_mul v4 v5) ms
    (by rw [h 2, e3]; ring)
  have u7 := U_of u3 (U_mul (U_mul v4 v5) v6) (h 3)
  obtain ⟨t3, ut3, ht3⟩ := U_inv u3
  have mt := U_R ut3
  have ⟨a4, ma4, ea4⟩ := uw4
  have ⟨a6, ma6, ea6⟩ := uw6
  have h7 : x 7 * x 3 = (x 4 + 1) * (x 5 + 1) * (x 6 + 1) := h 3
  rw [e1, e4] at c5
  rw [e2, e4, e5] at c6
  rw [e3, e4, e5, e6] at h7
  rw [e3] at ht3
  -- the key congruence
  obtain ⟨g, mg, e7⟩ : ∃ g ∈ R, x 7 + 1 = 16 * s * g :=
    ⟨(1 + a4 - q * a6 - p * w5 + s * (w5 * (1 + a6) + w4 * (3 + 4 * q + 4 * s * w5 + 2 * w5 + w6
        + 4 * s * w5 * w6))) * t3, by aesop (config := {enableSimp := false}),
      by linear_combination t3 * (h7 + 2 * s * (4 * ea4 + 4 * (s * w5 - q) * ea6 + 2 * c5 + c6))
          - (x 7 + 1) * ht3⟩
  have h0 : x 7 + 1 ≠ 0 := (add_pos (hx 7) one_pos).ne'
  simp [e7] at h0
  obtain ⟨s0, g0⟩ := h0
  obtain ⟨w8, m8, uw8, -, e8, v8, r8⟩ := key (x 8) g uw4 (U_mul v5 v6) mg
    (mul_left_cancel₀ s0 (by linear_combination (h 4 + (x 5 + 1) * (x 6 + 1) * e7 - x 8 * e4) / 8))
  obtain ⟨w9, m9, uw9, -, e9, v9, r9⟩ := key (x 9) (2 * g) uw5 (U_mul v6 v8) (mul_mem (ofNat_mem _ _) mg)
    (mul_left_cancel₀ s0 (by linear_combination (h 5 + (x 6 + 1) * (x 8 + 1) * e7 - x 9 * e5) / 4))
  obtain ⟨w10, m10, uw10, -, e10, v10, r10⟩ := key (x 10) (4 * g) uw6 (U_mul v8 v9) (mul_mem (ofNat_mem _ _) mg)
    (mul_left_cancel₀ s0 (by linear_combination (h 6 + (x 8 + 1) * (x 9 + 1) * e7 - x 10 * e6) / 2))
  have u11 := U_of u7 (U_mul (U_mul v8 v9) v10) (h 7)
  have ⟨a8, ma8, ea8⟩ := uw8
  have ⟨a9, ma9, ea9⟩ := uw9
  have ⟨a10, ma10, ea10⟩ := uw10
  obtain ⟨j, hj⟩ : ∃ j, j = w10 + g * w8 * w9 + 2 * g * w8 * w10 + 4 * g * w9 * w10
      + 8 * g * g * w8 * w9 * w10 + 2 * s := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = w8 + 2 * w9 + 4 * j := ⟨_, rfl⟩
  have mj : j ∈ R := by rw [hj]; aesop (config := {enableSimp := false})
  have uH : U H := ⟨a8 + w9 + 2 * j, by aesop (config := {enableSimp := false}), by rw [hH, ea8]; ring⟩
  have mH := U_R uH
  have h11 : x 11 * x 7 = (x 8 + 1) * (x 9 + 1) * (x 10 + 1) := h 7
  rw [e8, e9, e10] at h11
  have k : (x 11 + 1) * x 7 = 2 * g * H := by
    linear_combination h11 + e7 - 2 * g * hH - 8 * g * hj
  have h12 : x 12 * x 8 = (x 9 + 1) * (x 10 + 1) * (x 11 + 1) := h 8
  rw [e8, e9, e10] at h12
  have c12 : x 12 * (w8 * x 7) = w8 * x 7 + 4 * (1 + a8 + a9 + j + g * H * (w9 + 2 * w10
      + 8 * g * w9 * w10) - 4 * s * g * w8) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero g0) (by
      linear_combination x 7 * h12 + (4 * g * w9 + 1) * (8 * g * w10 + 1) * k
        + 2 * g * (2 * ea8 + 2 * ea9 + hH - w8 * e7))
  obtain ⟨p', mp', e12⟩ := M_of (U_mul uw8 u7) (by aesop (config := {enableSimp := false})) c12
  have h13 : x 13 * x 9 = (x 10 + 1) * (x 11 + 1) * (x 12 + 1) := h 9
  rw [e9, e10] at h13
  have m13 : x 13 * (w9 * x 7) = (8 * g * w10 + 1) * H * (1 + 2 * p') :=
    mul_left_cancel₀ (mul_ne_zero four_ne_zero g0) (by
      linear_combination x 7 * h13 + (8 * g * w10 + 1) * (x 12 + 1) * k
        + 2 * g * H * (8 * g * w10 + 1) * e12)
  obtain ⟨q', mq', e13⟩ := M_of (x := x 13) (U_mul uw9 u7)
    (by aesop (config := {enableSimp := false}) : a9 - a10 - s + j + p' * (w9 + 2 * j) + g * (H * w10 * (1 + 4 * p' - 4 * g * w9)
      + 2 * s * ((1 + 4 * p') * w8 - 2 * w9) - w8 * w9 - w9 * w9 - w8 * w10 - 2 * w9 * w10
      - 4 * g * w8 * w9 * w10 - 2 * j * w9) ∈ R)
    (by linear_combination m13 - c12 / 2 + (w8 * x 7 / 2) * e12 + (2 * p' * w8 - w9) * e7 + ea8
      + 3 * ea9 - 2 * ea10 + (1 + 2 * p' - 2 * g * w9) * hH - 2 * hj)
  have h14 : x 14 * x 10 = (x 11 + 1) * (x 12 + 1) * (x 13 + 1) := h 10
  rw [e10] at h14
  have u14 : U (x 14) := U_of (U_mul uw10 u7) (U_mul (U_mul uH ⟨p', mp', rfl⟩) ⟨q', mq', rfl⟩)
    (mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) g0) (by
      linear_combination x 7 * h14 + (x 12 + 1) * (x 13 + 1) * k
        + 2 * g * H * ((x 13 + 1) * e12 + 2 * (1 + 2 * p') * e13)))
  refine ⟨fun i hi => ?_, u11, ⟨p', mp', e12⟩, ⟨q', mq', e13⟩, u14⟩
  interval_cases i
  exacts [U_R u0, U_R u1, U_R u2, U_R u3, r4, r5, r6, U_R u7, r8, r9, r10]

private theorem block (k : ℕ) : (∀ i < 11 * k, a i ∈ R) ∧
    U (a (11 * k)) ∧ M (a (11 * k + 1)) ∧ M (a (11 * k + 2)) ∧ U (a (11 * k + 3)) := by
  induction k with
  | zero =>
    have m : M 1 := ⟨0, zero_mem _, by ring⟩
    have u : U 1 := ⟨0, zero_mem _, by ring⟩
    exact ⟨by simp, u, m, m, u⟩
  | succ k ih =>
    obtain ⟨h, u0, m1, m2, u3⟩ := ih
    have s := step11 (fun i => a (11 * k + i)) (fun _ => a_pos _) (fun i => a_rel (11 * k + i))
      u0 m1 m2 u3
    refine ⟨fun i hi => ?_, s.2⟩
    rcases lt_or_ge i (11 * k) with hk | hk
    · exact h i hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact s.1 j (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_248604.main := by
  intro n
  obtain ⟨k, h⟩ : (a n) ∈ Z := by
    rw [a_eq]
    exact mul_mem (mul_mem (bq_Z _) (bq_Z _)) (bq_Z _)
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one
    ((Nat.Coprime.pow_right k (Nat.coprime_two_right.2 ((block (n + 1)).1 n (by omega)))).eq_one_of_dvd h)).symm⟩

end
