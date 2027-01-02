import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Block 28 < m ≤ 35: only m = 30 has a proper divisor r with two distinct primes. For r = 6, 10, 15 the
-- coprimality hypothesis forces c = M * e with e dividing the rest R of 29!; one kernel computation per r shows
-- 4 r c + 1 is never a square (small-prime residue test, else a Newton square-root certificate).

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

def isqrtK (n : ℕ) : ℕ := isqrtIter 200 n (2 ^ 56)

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

def qrOK (q n : ℕ) : Bool := (List.range q).any fun y => y * y % q == n % q

theorem qr_of_sq (q n x : ℕ) (hq : 0 < q) (hx : x ^ 2 = n) : qrOK q n = true := by
  unfold qrOK
  rw [List.any_eq_true]
  refine ⟨x % q, List.mem_range.2 (Nat.mod_lt _ hq), ?_⟩
  rw [beq_iff_eq, ← hx, pow_two, Nat.mul_mod x x q]

def notSqQ (n : ℕ) : Bool :=
  !(qrOK 7 n) || !(qrOK 11 n) || !(qrOK 13 n) || !(qrOK 17 n) || !(qrOK 19 n) || !(qrOK 23 n) || notSq n

theorem notSqQ_spec (n : ℕ) (h : notSqQ n = true) (x : ℕ) : x ^ 2 ≠ n := by
  intro hx
  have h7 := qr_of_sq 7 n x (by norm_num) hx
  have h11 := qr_of_sq 11 n x (by norm_num) hx
  have h13 := qr_of_sq 13 n x (by norm_num) hx
  have h17 := qr_of_sq 17 n x (by norm_num) hx
  have h19 := qr_of_sq 19 n x (by norm_num) hx
  have h23 := qr_of_sq 23 n x (by norm_num) hx
  unfold notSqQ at h
  rw [h7, h11, h13, h17, h19, h23] at h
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

def K_m30_r6_chk : Bool := allN2 (fun t => notSqQ (4 * 6 * (2^25 * 3^13) * (5^(t % 7) * (7^(t / 7 % 5) * (11^(t / 35 % 3) * (13^(t / 105 % 3) * (17^(t / 315 % 2) * (19^(t / 630 % 2) * (23^(t / 1260 % 2) * (29^(t / 2520 % 2))))))))) + 1)) 51

set_option maxHeartbeats 0 in
theorem K_m30_r6 (c x : ℕ) (hc : c ∣ (30-1).factorial) (hcop : Nat.Coprime 6 ((30-1).factorial / c))
    (hx : x ^ 2 = 4 * 6 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((30-1).factorial) 6 (2^25 * 3^13) (5^6 * (7^4 * (11^2 * (13^2 * (17^1 * (19^1 * (23^1 * (29^1)))))))) 25 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp he7
  have hall : K_m30_r6_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) (by omega)
  try dsimp only at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) % 7 = i0 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 7 % 5 = i1 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 35 % 3 = i2 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 105 % 3 = i3 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 315 % 2 = i4 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 630 % 2 = i5 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 1260 % 2 = i6 by omega] at h
  rw [show (i0 + 7 * i1 + 35 * i2 + 105 * i3 + 315 * i4 + 630 * i5 + 1260 * i6 + 2520 * i7) / 2520 % 2 = i7 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)

def K_m30_r10_chk : Bool := allN2 (fun t => notSqQ (4 * 10 * (2^25 * 5^6) * (3^(t % 14) * (7^(t / 14 % 5) * (11^(t / 70 % 3) * (13^(t / 210 % 3) * (17^(t / 630 % 2) * (19^(t / 1260 % 2) * (23^(t / 2520 % 2) * (29^(t / 5040 % 2))))))))) + 1)) 101

set_option maxHeartbeats 0 in
theorem K_m30_r10 (c x : ℕ) (hc : c ∣ (30-1).factorial) (hcop : Nat.Coprime 10 ((30-1).factorial / c))
    (hx : x ^ 2 = 4 * 10 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((30-1).factorial) 10 (2^25 * 5^6) (3^13 * (7^4 * (11^2 * (13^2 * (17^1 * (19^1 * (23^1 * (29^1)))))))) 25 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp he7
  have hall : K_m30_r10_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) (by omega)
  try dsimp only at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) % 14 = i0 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 14 % 5 = i1 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 70 % 3 = i2 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 210 % 3 = i3 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 630 % 2 = i4 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 1260 % 2 = i5 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 2520 % 2 = i6 by omega] at h
  rw [show (i0 + 14 * i1 + 70 * i2 + 210 * i3 + 630 * i4 + 1260 * i5 + 2520 * i6 + 5040 * i7) / 5040 % 2 = i7 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)

def K_m30_r15_chk : Bool := allN2 (fun t => notSqQ (4 * 15 * (3^13 * 5^6) * (2^(t % 26) * (7^(t / 26 % 5) * (11^(t / 130 % 3) * (13^(t / 390 % 3) * (17^(t / 1170 % 2) * (19^(t / 2340 % 2) * (23^(t / 4680 % 2) * (29^(t / 9360 % 2))))))))) + 1)) 188

set_option maxHeartbeats 0 in
theorem K_m30_r15 (c x : ℕ) (hc : c ∣ (30-1).factorial) (hcop : Nat.Coprime 15 ((30-1).factorial / c))
    (hx : x ^ 2 = 4 * 15 * c + 1) : False := by
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((30-1).factorial) 15 (3^13 * 5^6) (2^25 * (7^4 * (11^2 * (13^2 * (17^1 * (19^1 * (23^1 * (29^1)))))))) 13 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp he7
  have hall : K_m30_r15_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) (by omega)
  try dsimp only at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) % 26 = i0 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 26 % 5 = i1 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 130 % 3 = i2 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 390 % 3 = i3 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 1170 % 2 = i4 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 2340 % 2 = i5 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 4680 % 2 = i6 by omega] at h
  rw [show (i0 + 26 * i1 + 130 * i2 + 390 * i3 + 1170 * i4 + 2340 * i5 + 4680 * i6 + 9360 * i7) / 9360 % 2 = i7 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)


theorem a099119k_no_two : ∀ m r a : ℕ, r.Prime → m = r ^ a →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m := by
  rintro m r a hr rfl ⟨p, q, hp, hq, hpq, hd⟩
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p q) hd))
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q p) hd))
  exact hpq (h1.trans h2.symm)

theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m r c x hm hmN hr hrm hc hcop hpq hx
  interval_cases m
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
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 2 2 1 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 3 3 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 5 5 1 (by norm_num) (by norm_num))
    · exact (K_m30_r6 c x hc hcop hx).elim
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact (K_m30_r10 c x hc hcop hx).elim
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact (K_m30_r15 c x hc hcop hx).elim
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
  · interval_cases r
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (a099119k_no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 4 2 2 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 8 2 3 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 16 2 4 (by norm_num) (by norm_num))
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
    · exact absurd hpq (a099119k_no_two 11 11 1 (by norm_num) (by norm_num))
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
    · exact absurd hpq (a099119k_no_two 17 17 1 (by norm_num) (by norm_num))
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
    · exact absurd hpq (a099119k_no_two 5 5 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (a099119k_no_two 7 7 1 (by norm_num) (by norm_num))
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
