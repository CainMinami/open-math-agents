import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- m = 40, r = 20, chunk 0 ≤ v_3(c) < 3: the coprimality hypothesis forces c = M * e with e dividing the rest
-- of 39!; one kernel computation over the 41472 cases of this chunk shows 4 r c + 1 is never a square.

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

def isqrtK (n : ℕ) : ℕ := isqrtIter 200 n (2 ^ 80)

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

theorem qrm41 : ∀ y, y < 41 → bitB 1870503675703 (y * y % 41) = true := by decide
theorem qrm43 : ∀ y, y < 43 → bitB 3678700564051 (y * y % 43) = true := by decide
theorem qrm47 : ∀ y, y < 47 → bitB 4626135339999 (y * y % 47) = true := by decide
theorem qrm53 : ∀ y, y < 53 → bitB 5310023542746835 (y * y % 53) = true := by decide
theorem qrm59 : ∀ y, y < 59 → bitB 156326468341437115 (y * y % 59) = true := by decide
theorem qrm61 : ∀ y, y < 61 → bitB 1662926210933060155 (y * y % 61) = true := by decide
theorem qrm67 : ∀ y, y < 67 → bitB 61808106872519771731 (y * y % 67) = true := by decide
theorem qrm71 : ∀ y, y < 71 → bitB 20052041432995567487 (y * y % 71) = true := by decide
theorem qrm73 : ∀ y, y < 73 → bitB 9059857384996697084767 (y * y % 73) = true := by decide

def notSqQ (n : ℕ) : Bool :=
  !(bitB 1870503675703 (n % 41)) || !(bitB 3678700564051 (n % 43)) || !(bitB 4626135339999 (n % 47)) || !(bitB 5310023542746835 (n % 53)) || !(bitB 156326468341437115 (n % 59)) || !(bitB 1662926210933060155 (n % 61)) || !(bitB 61808106872519771731 (n % 67)) || !(bitB 20052041432995567487 (n % 71)) || !(bitB 9059857384996697084767 (n % 73)) || notSq n

theorem notSqQ_spec (n : ℕ) (h : notSqQ n = true) (x : ℕ) : x ^ 2 ≠ n := by
  intro hx
  have h41 := qr_of_sq 41 _ n x (by norm_num) qrm41 hx
  have h43 := qr_of_sq 43 _ n x (by norm_num) qrm43 hx
  have h47 := qr_of_sq 47 _ n x (by norm_num) qrm47 hx
  have h53 := qr_of_sq 53 _ n x (by norm_num) qrm53 hx
  have h59 := qr_of_sq 59 _ n x (by norm_num) qrm59 hx
  have h61 := qr_of_sq 61 _ n x (by norm_num) qrm61 hx
  have h67 := qr_of_sq 67 _ n x (by norm_num) qrm67 hx
  have h71 := qr_of_sq 71 _ n x (by norm_num) qrm71 hx
  have h73 := qr_of_sq 73 _ n x (by norm_num) qrm73 hx
  unfold notSqQ at h
  rw [h41, h43, h47, h53, h59, h61, h67, h71, h73] at h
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

theorem vbound (p i Z a b : ℕ) (hp : p.Prime) (hZ : Nat.Coprime p Z)
    (ha : p ^ a ∣ Z * p ^ i) (hb : ¬ p ^ b ∣ Z * p ^ i) : a ≤ i ∧ i < b := by
  constructor
  · by_contra h
    have h1 : p ^ (i + 1) ∣ Z * p ^ i := dvd_trans (Nat.pow_dvd_pow p (by omega)) ha
    rw [pow_succ, mul_comm Z] at h1
    have h2 : p ∣ Z := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos i) h1
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hZ h2
  · by_contra h
    exact hb (dvd_trans (Nat.pow_dvd_pow p (by omega)) (dvd_mul_left _ _))

def C8_chk : Bool := allN2 (fun t => notSqQ (4 * 20 * (2^35 * 5^8) * (3^((0 + t % 3)) * (7^(t / 3 % 6) * (11^(t / 18 % 4) * (13^(t / 72 % 4) * (17^(t / 288 % 3) * (19^(t / 864 % 3) * (23^(t / 2592 % 2) * (29^(t / 5184 % 2) * (31^(t / 10368 % 2) * (37^(t / 20736 % 2))))))))))) + 1)) 415

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c x hc hcop hb hx
  have ha : 3 ^ 0 ∣ c := one_dvd _
  obtain ⟨e0, he0, rfl⟩ := key_lemma ((40-1).factorial) 20 (2^35 * 5^8) (3^18 * (7^5 * (11^3 * (13^3 * (17^2 * (19^2 * (23^1 * (29^1 * (31^1 * (37^1)))))))))) 35 c (Nat.factorial_ne_zero _) (by decide +kernel) (by decide +kernel) hc hcop
  obtain ⟨y0, e1, hy0, he1, rfl⟩ := Nat.dvd_mul.mp he0
  obtain ⟨y1, e2, hy1, he2, rfl⟩ := Nat.dvd_mul.mp he1
  obtain ⟨y2, e3, hy2, he3, rfl⟩ := Nat.dvd_mul.mp he2
  obtain ⟨y3, e4, hy3, he4, rfl⟩ := Nat.dvd_mul.mp he3
  obtain ⟨y4, e5, hy4, he5, rfl⟩ := Nat.dvd_mul.mp he4
  obtain ⟨y5, e6, hy5, he6, rfl⟩ := Nat.dvd_mul.mp he5
  obtain ⟨y6, e7, hy6, he7, rfl⟩ := Nat.dvd_mul.mp he6
  obtain ⟨y7, e8, hy7, he8, rfl⟩ := Nat.dvd_mul.mp he7
  obtain ⟨y8, e9, hy8, he9, rfl⟩ := Nat.dvd_mul.mp he8
  obtain ⟨i0, hi0, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hy0
  obtain ⟨i1, hi1, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp hy1
  obtain ⟨i2, hi2, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 11)).mp hy2
  obtain ⟨i3, hi3, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 13)).mp hy3
  obtain ⟨i4, hi4, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).mp hy4
  obtain ⟨i5, hi5, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).mp hy5
  obtain ⟨i6, hi6, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 23)).mp hy6
  obtain ⟨i7, hi7, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29)).mp hy7
  obtain ⟨i8, hi8, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 31)).mp hy8
  obtain ⟨i9, hi9, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 37)).mp he9
  have hre : (2^35 * 5^8) * (3^i0 * (7^i1 * (11^i2 * (13^i3 * (17^i4 * (19^i5 * (23^i6 * (29^i7 * (31^i8 * (37^i9)))))))))) = (2^35 * 5^8) * (7^i1 * (11^i2 * (13^i3 * (17^i4 * (19^i5 * (23^i6 * (29^i7 * (31^i8 * (37^i9))))))))) * 3 ^ i0 := by ring
  rw [hre] at ha hb
  have hZ : Nat.Coprime 3 ((2^35 * 5^8) * (7^i1 * (11^i2 * (13^i3 * (17^i4 * (19^i5 * (23^i6 * (29^i7 * (31^i8 * (37^i9)))))))))) :=
    Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 7)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 11)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 13)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 17)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 19)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 23)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 29)) (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 31)) (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 37))))))))))
  obtain ⟨hlo, hhi⟩ := vbound 3 i0 _ 0 3 (by norm_num) hZ ha hb
  have hall : C8_chk = true := by decide +kernel
  have h := allN2_spec _ _ hall ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) (by omega)
  try dsimp only at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) % 3 = i0 - 0 by omega] at h
  rw [show 0 + (i0 - 0) = i0 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 3 % 6 = i1 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 18 % 4 = i2 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 72 % 4 = i3 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 288 % 3 = i4 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 864 % 3 = i5 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 2592 % 2 = i6 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 5184 % 2 = i7 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 10368 % 2 = i8 by omega] at h
  rw [show ((i0 - 0) + 3 * i1 + 18 * i2 + 72 * i3 + 288 * i4 + 864 * i5 + 2592 * i6 + 5184 * i7 + 10368 * i8 + 20736 * i9) / 20736 % 2 = i9 by omega] at h
  exact notSqQ_spec _ h x (by rw [hx]; ring)
