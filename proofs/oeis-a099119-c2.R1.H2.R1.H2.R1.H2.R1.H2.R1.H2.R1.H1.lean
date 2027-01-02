import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Block 35 < m ≤ 39: only m = 36 has a proper divisor r with two distinct primes. For r = 6, 12, 18 the
-- coprimality hypothesis forces c = M * e with e dividing the rest R of 35!; one kernel computation per r shows
-- 4 r c + 1 is never a square (small-prime residue masks, else a Newton square-root certificate).

theorem key_lemma : ∀ F r M R j c : ℕ, F ≠ 0 → F = M * R → M ∣ r ^ j → c ∣ F →
    Nat.Coprime r (F / c) → ∃ e, e ∣ R ∧ c = M * e := by
  intro F r M R j c hF0 hF hM hc hcop
  obtain ⟨d, hd⟩ := hc
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, zero_mul]))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hF0 (by rw [hd, h, mul_zero]))
  rw [hd, Nat.mul_div_cancel_left d hc0] at hcop
  have hMd : Nat.Coprime M d := Nat.Coprime.coprime_dvd_left hM (Nat.Coprime.pow_left j hcop)
  have hdMR : d ∣ M * R := ⟨c, by rw [← hF, hd, mul_comm]⟩
  obtain ⟨e, he⟩ := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hMd) hdMR
  refine ⟨e, ⟨d, by rw [he, mul_comm]⟩, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd0
  rw [← hd, hF, he]
  ring

/-- Newton iteration for the integer square root, with fuel (kernel-reducible). -/
def isqrtIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then isqrtIter f n ((x + n / x) / 2) else x

def isqrtK (n : ℕ) : ℕ := isqrtIter 200 n (2 ^ 72)

/-- `n` is certified not to be a perfect square by `s = isqrtK n`: `s² < n < (s+1)²`. -/
def notSq (n : ℕ) : Bool := let s := isqrtK n; decide (s * s < n) && decide (n < (s + 1) * (s + 1))

theorem notSq_spec (n : ℕ) (h : notSq n = true) (x : ℕ) : x ^ 2 ≠ n := by
  intro hx
  unfold notSq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  set s := isqrtK n
  rcases le_or_gt x s with hxs | hxs
  · have := Nat.mul_self_le_mul_self hxs
    nlinarith
  · have : s + 1 ≤ x := hxs
    have := Nat.mul_self_le_mul_self this
    nlinarith

def allB (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

theorem allB_spec (n : ℕ) (f : ℕ → Bool) (h : allB n f = true) (i : ℕ) (hi : i < n) : f i = true := by
  unfold allB at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)


def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allN f k && f k

theorem allN_spec (f : ℕ → Bool) (n : ℕ) (h : allN f n = true) (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact ih h.1 h'
    · rw [h']; exact h.2

/-- Bit `k` of `mask` is set. -/
def bitB (mask k : ℕ) : Bool := (mask >>> k) % 2 == 1

theorem qr_of_sq (q mask n x : ℕ) (hq : 0 < q)
    (hm : ∀ y, y < q → bitB mask (y * y % q) = true) (hx : x ^ 2 = n) : bitB mask (n % q) = true := by
  have := hm (x % q) (Nat.mod_lt _ hq)
  rwa [← Nat.mul_mod, ← pow_two, hx] at this

theorem qrm7 : ∀ y, y < 7 → bitB 23 (y * y % 7) = true := by decide
theorem qrm11 : ∀ y, y < 11 → bitB 571 (y * y % 11) = true := by decide
theorem qrm13 : ∀ y, y < 13 → bitB 5659 (y * y % 13) = true := by decide
theorem qrm17 : ∀ y, y < 17 → bitB 107287 (y * y % 17) = true := by decide
theorem qrm19 : ∀ y, y < 19 → bitB 199411 (y * y % 19) = true := by decide
theorem qrm23 : ∀ y, y < 23 → bitB 340831 (y * y % 23) = true := by decide
theorem qrm29 : ∀ y, y < 29 → bitB 332473075 (y * y % 29) = true := by decide
theorem qrm31 : ∀ y, y < 31 → bitB 303908791 (y * y % 31) = true := by decide
theorem qrm37 : ∀ y, y < 37 → bitB 96068509339 (y * y % 37) = true := by decide

def notSqQ (n : ℕ) : Bool :=
  !(bitB 23 (n % 7)) || !(bitB 571 (n % 11)) || !(bitB 5659 (n % 13)) || !(bitB 107287 (n % 17)) || !(bitB 199411 (n % 19)) || !(bitB 340831 (n % 23)) || !(bitB 332473075 (n % 29)) || !(bitB 303908791 (n % 31)) || !(bitB 96068509339 (n % 37)) || notSq n

theorem notSqQ_spec (n : ℕ) (h : notSqQ n = true) (x : ℕ) : x ^ 2 ≠ n := by
  intro hx
  have h7 := qr_of_sq 7 _ n x (by norm_num) qrm7 hx
  have h11 := qr_of_sq 11 _ n x (by norm_num) qrm11 hx
  have h13 := qr_of_sq 13 _ n x (by norm_num) qrm13 hx
  have h17 := qr_of_sq 17 _ n x (by norm_num) qrm17 hx
  have h19 := qr_of_sq 19 _ n x (by norm_num) qrm19 hx
  have h23 := qr_of_sq 23 _ n x (by norm_num) qrm23 hx
  have h29 := qr_of_sq 29 _ n x (by norm_num) qrm29 hx
  have h31 := qr_of_sq 31 _ n x (by norm_num) qrm31 hx
  have h37 := qr_of_sq 37 _ n x (by norm_num) qrm37 hx
  unfold notSqQ at h
  rw [h7, h11, h13, h17, h19, h23, h29, h31, h37] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact notSq_spec n h x hx

/-- Two-level loop: blocks of 100, so kernel recursion stays shallow. -/
def allN2 (f : ℕ → Bool) (K : ℕ) : Bool := allN (fun b => allN (fun i => f (b * 100 + i)) 100) K

theorem allN2_spec (f : ℕ → Bool) (K : ℕ) (h : allN2 f K = true) (t : ℕ) (ht : t < 100 * K) : f t = true := by
  have h1 := allN_spec _ _ h (t / 100) (by omega)
  have h2 := allN_spec _ _ h1 (t % 100) (Nat.mod_lt _ (by norm_num))
  beta_reduce at h2
  rw [Nat.div_add_mod' t 100] at h2
  exact h2

def K_m36_r6_chk : Bool := allN2 (fun t => notSqQ (4 * 6 * (2^32 * 3^15) * (5^(t % 9) * (7^(t / 9 % 6) * (11^(t / 54 % 4) * (13^(t / 216 % 3) * (17^(t / 648 % 3) * (19^(t / 1944 % 2) * (23^(t / 3888 % 2) * (29^(t / 7776 % 2) * (31^(t / 15552 % 2)))))))))) + 1)) 312

set_option maxHeartbeats 0 in
theorem K_m36_r6 (c x : ℕ) (hc : c ∣ (36-1).factorial) (hcop : Nat.Coprime 6 ((36-1).factorial / c))
    (hx : x ^ 2 = 4 * 6 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((36-1).factorial) 6 (2^32 * 3^15) (5^8 * (7^5 * (11^3 * (13^2 * (17^2 * (19^1 * (23^1 * (29^1 * (31^1))))))))) 32 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨y7, e8, hy7, he8, rfl⟩ := Nat.dvd_mul.mp he7
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp hy7
  obtain ⟨i8, hi8, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 31)).mp he8
  have hall : K_m36_r6_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) (by omega)
  try dsimp only at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) % 9 = i0 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 9 % 6 = i1 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 54 % 4 = i2 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 216 % 3 = i3 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 648 % 3 = i4 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 1944 % 2 = i5 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 3888 % 2 = i6 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 7776 % 2 = i7 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 15552 % 2 = i8 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)

def K_m36_r12_chk : Bool := allN2 (fun t => notSqQ (4 * 12 * (2^32 * 3^15) * (5^(t % 9) * (7^(t / 9 % 6) * (11^(t / 54 % 4) * (13^(t / 216 % 3) * (17^(t / 648 % 3) * (19^(t / 1944 % 2) * (23^(t / 3888 % 2) * (29^(t / 7776 % 2) * (31^(t / 15552 % 2)))))))))) + 1)) 312

set_option maxHeartbeats 0 in
theorem K_m36_r12 (c x : ℕ) (hc : c ∣ (36-1).factorial) (hcop : Nat.Coprime 12 ((36-1).factorial / c))
    (hx : x ^ 2 = 4 * 12 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((36-1).factorial) 12 (2^32 * 3^15) (5^8 * (7^5 * (11^3 * (13^2 * (17^2 * (19^1 * (23^1 * (29^1 * (31^1))))))))) 32 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨y7, e8, hy7, he8, rfl⟩ := Nat.dvd_mul.mp he7
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp hy7
  obtain ⟨i8, hi8, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 31)).mp he8
  have hall : K_m36_r12_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) (by omega)
  try dsimp only at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) % 9 = i0 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 9 % 6 = i1 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 54 % 4 = i2 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 216 % 3 = i3 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 648 % 3 = i4 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 1944 % 2 = i5 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 3888 % 2 = i6 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 7776 % 2 = i7 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 15552 % 2 = i8 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)

def K_m36_r18_chk : Bool := allN2 (fun t => notSqQ (4 * 18 * (2^32 * 3^15) * (5^(t % 9) * (7^(t / 9 % 6) * (11^(t / 54 % 4) * (13^(t / 216 % 3) * (17^(t / 648 % 3) * (19^(t / 1944 % 2) * (23^(t / 3888 % 2) * (29^(t / 7776 % 2) * (31^(t / 15552 % 2)))))))))) + 1)) 312

set_option maxHeartbeats 0 in
theorem K_m36_r18 (c x : ℕ) (hc : c ∣ (36-1).factorial) (hcop : Nat.Coprime 18 ((36-1).factorial / c))
    (hx : x ^ 2 = 4 * 18 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((36-1).factorial) 18 (2^32 * 3^15) (5^8 * (7^5 * (11^3 * (13^2 * (17^2 * (19^1 * (23^1 * (29^1 * (31^1))))))))) 32 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨y7, e8, hy7, he8, rfl⟩ := Nat.dvd_mul.mp he7
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp hy7
  obtain ⟨i8, hi8, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 31)).mp he8
  have hall : K_m36_r18_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) (by omega)
  try dsimp only at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) % 9 = i0 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 9 % 6 = i1 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 54 % 4 = i2 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 216 % 3 = i3 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 648 % 3 = i4 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 1944 % 2 = i5 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 3888 % 2 = i6 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 7776 % 2 = i7 by omega] at h
  rw [show (i0 + 9 * i1 + 54 * i2 + 216 * i3 + 648 * i4 + 1944 * i5 + 3888 * i6 + 7776 * i7 + 15552 * i8) / 15552 % 2 = i8 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)


theorem a099119k_no_two : ∀ m r a : ℕ, r.Prime → m = r ^ a →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m := by
  rintro m r a hr rfl ⟨p, q, hp, hq, hpq, hd⟩
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p q) hd))
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q p) hd))
  exact hpq (h1.trans h2.symm)

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m r c x hm hmN hr hrm hc hcop hpq hx
  interval_cases m
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 2 2 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 3 3 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 4 2 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact (K_m36_r6 c x hc hcop hx).elim
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 9 3 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · exact (K_m36_r12 c x hc hcop hx).elim
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact (K_m36_r18 c x hc hcop hx).elim
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 19 19 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 13 13 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
