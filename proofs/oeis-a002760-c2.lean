import OMAStatements.S_oeis_a002760_c2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a002760-c2.lean
-- Credit: @kent234535 (original proof on main; Codex, gpt-6.3-astra)
-- Credit: @faddat (shorter replacement)

open OMA.S_oeis_a002760_c2

private lemma unit_cube (u : GaussianInt) (hu : IsUnit u) : ∃ v : GaussianInt, v ^ 3 = u := by
  obtain ⟨a, b⟩ := u
  have h : a * a + b * b = 1 := by
    simpa [Zsqrtd.norm] using (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) _).2 hu
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
  refine ⟨⟨a, -b⟩, ?_⟩
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at h <;> rfl

private lemma square_first (x y : ℕ) (h : y ^ 2 + 1 = x ^ 3) : y = 0 := by
  have hy2 : y % 2 = 0 := by
    have hm := congrArg (· % 4) h
    have hy := Nat.mod_lt y (by decide : 0 < 4)
    have hx := Nat.mod_lt x (by decide : 0 < 4)
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod x] at hm
    by_contra hn
    rcases (show y % 4 = 1 ∨ y % 4 = 3 by omega) with hy' | hy' <;>
      rw [hy'] at hm <;> interval_cases x % 4 <;> norm_num at hm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (y : ℤ) = 2 * k := ⟨y / 2, by omega⟩
  let p : GaussianInt := ⟨y, 1⟩
  let q : GaussianInt := ⟨y, -1⟩
  have hp : IsCoprime p q := ⟨⟨k, -1⟩, ⟨-k, 0⟩, by apply Zsqrtd.ext <;> simp [p, q, hk] <;> ring⟩
  have hq : p * q = (⟨x, 0⟩ : GaussianInt) ^ 3 := by
    apply Zsqrtd.ext <;> simp [p, q, pow_succ] <;> norm_cast <;> nlinarith
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hp hq
  obtain ⟨v, hv⟩ := unit_cube u u.isUnit
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ 3 = p :=
    ⟨(z * v).re, (z * v).im, by rw [mul_pow, hv, hu]⟩
  have hi := congrArg Zsqrtd.im hab
  have hr := congrArg Zsqrtd.re hab
  simp [p, pow_succ] at hi hr
  have hd : b ∣ (1 : ℤ) := ⟨3 * a ^ 2 - b ^ 2, by nlinarith⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with rfl | rfl
  · have : 3 * a ^ 2 = 2 := by linarith
    omega
  · have : a = 0 := by nlinarith
    subst a; norm_num at hr; omega

private structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

private lemma triple_ext {x y : Triple} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

private def prodT (x y : Triple) : Triple :=
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩

private def E : ℕ → Triple
  | 0 => ⟨1, 0, 0⟩
  | n + 1 => prodT (E n) ⟨-1, 1, 0⟩

private lemma E_add (m n : ℕ) : E (m + n) = prodT (E m) (E n) := by
  induction n with
  | zero => apply triple_ext <;> simp [E, prodT]
  | succ n ih => rw [← Nat.add_assoc, E, ih, E]; apply triple_ext <;> simp [prodT] <;> ring

private lemma E_nine (k : ℕ) : ∃ x y z : ℤ, E (9 * k) = ⟨1 + 9 * x, 9 * y, 9 * z⟩ := by
  induction k with
  | zero => exact ⟨0, 0, 0, rfl⟩
  | succ k ih =>
    obtain ⟨x, y, z, h⟩ := ih
    rw [Nat.mul_succ, E_add, h, show E 9 = ⟨-161, -99, 180⟩ by rfl]
    refine ⟨-18 - 161 * x + 360 * y - 198 * z, -11 - 99 * x - 161 * y + 360 * z,
      20 + 180 * x - 99 * y - 161 * z, ?_⟩
    apply triple_ext <;> simp [prodT] <;> ring

private def Regular (t : Triple) : Prop :=
  ∃ a s b c : ℤ, a % 3 = 1 ∧ s ≠ 0 ∧ c % 3 ≠ 0 ∧ (b - c) % 3 ≠ 0 ∧ t = ⟨a, 3 * s * b, 3 * s * c⟩

private lemma regular_cube (t : Triple) (h : Regular t) : Regular (prodT (prodT t t) t) := by
  obtain ⟨a, s, b, c, ha, hs, hc, hbc, rfl⟩ := h
  let A := a ^ 3 + 54 * s ^ 3 * b ^ 3 + 108 * s ^ 3 * c ^ 3 + 108 * a * s ^ 2 * b * c
  let B := a ^ 2 * b + 6 * a * s * c ^ 2 + 18 * s ^ 2 * b ^ 2 * c
  let C := a ^ 2 * c + 3 * a * s * b ^ 2 + 18 * s ^ 2 * b * c ^ 2
  have ha' : a = 1 + 3 * (a / 3) := by omega
  have hA : A % 3 = 1 := by dsimp [A]; rw [ha']; ring_nf; omega
  have hB : B % 3 = b % 3 := by dsimp [B]; rw [ha']; ring_nf; omega
  have hC : C % 3 = c % 3 := by dsimp [C]; rw [ha']; ring_nf; omega
  refine ⟨A, 3 * s, B, C, hA, by omega, by omega, by omega, ?_⟩
  apply triple_ext <;> simp [prodT, A, B, C] <;> ring

private lemma regular (k : ℕ) (hk : 0 < k) : Regular (E (3 * k)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let l := k / 3
    rcases (show k = 3 * l ∨ k = 3 * l + 1 ∨ k = 3 * l + 2 by omega) with h | h | h
    · have hl : 0 < l ∧ l < k := by omega
      rw [show 3 * k = 3 * l + 3 * l + 3 * l by omega, E_add, E_add]
      exact regular_cube _ (ih l hl.2 hl.1)
    · obtain ⟨x, y, z, he⟩ := E_nine l
      rw [show 3 * k = 9 * l + 3 by omega, E_add, he, show E 3 = ⟨1, 3, -3⟩ by rfl]
      refine ⟨1 + 9 * x - 54 * y + 54 * z, 1, 1 + 9 * x + 3 * y - 18 * z, -1 - 9 * x + 9 * y + 3 * z,
        by omega, by decide, by omega, by omega, ?_⟩
      apply triple_ext <;> simp [prodT] <;> ring
    · obtain ⟨x, y, z, he⟩ := E_nine l
      rw [show 3 * k = 9 * l + 6 by omega, E_add, he, show E 6 = ⟨-35, 24, 3⟩ by rfl]
      refine ⟨-35 - 315 * x + 54 * y + 432 * z, 1, 8 + 72 * x - 105 * y + 18 * z, 1 + 9 * x + 72 * y - 105 * z,
        by omega, by decide, by omega, by omega, ?_⟩
      apply triple_ext <;> simp [prodT] <;> ring

private lemma zero_c (n : ℕ) (h : (E n).c = 0) : n = 0 ∨ n = 1 := by
  by_cases hn : n < 3
  · interval_cases n
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h (by decide)
  let k := n / 3
  obtain ⟨a, s, b, c, ha, hs, hc, hbc, he⟩ := regular k (by omega)
  rcases (show n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 by omega) with e | e | e
  · rw [e, he] at h; simp [hs] at h; omega
  · rw [e, E_add, he, show E 1 = ⟨-1, 1, 0⟩ by rfl] at h
    have : 3 * s * (b - c) = 0 := by simp [prodT] at h; linarith
    simp [hs] at this; omega
  · rw [e, E_add, he, show E 2 = ⟨1, -2, 1⟩ by rfl] at h
    have : a + 3 * (s * c - 2 * s * b) = 0 := by simp [prodT] at h; linarith
    omega

private def N (a b c : ℤ) := a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c

private lemma box (x y z : ℝ) (lo : 1 ≤ x + y + z) (hi : x + y + z < 4)
    (hq : x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x ≤ 1) : -1 < x ∧ x < 2 := by
  have : (2 * x - y - z) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (y - z)]
  constructor <;> nlinarith

private lemma integral_box (a : ℤ) (t : ℝ) (ht : 1 ≤ t) (h : -1 < a * t ∧ a * t < 2) :
    0 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_contra hn
    have : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    nlinarith
  · by_contra hn
    have : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    nlinarith

private lemma norm_real (r : ℝ) (hr : r ^ 3 = 2) (a b c : ℤ) (h : N a b c = 1) :
    ((a : ℝ) + b * r + c * r ^ 2) *
      ((a : ℝ) ^ 2 + (b * r) ^ 2 + (c * r ^ 2) ^ 2 - a * (b * r) - (b * r) * (c * r ^ 2) - (c * r ^ 2) * a) = 1 := by
  have hn : (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 - 6 * a * b * c = 1 := by
    exact_mod_cast (show a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 1 from h)
  linear_combination hn + ((b : ℝ) ^ 3 + (c : ℝ) ^ 3 * (r ^ 3 + 2) - 3 * a * b * c) * hr

private lemma small_unit (r : ℝ) (hr : r ^ 3 = 2) (hr1 : 1 ≤ r) (a b c : ℤ) (hN : N a b c = 1)
    (lo : 1 ≤ (a : ℝ) + b * r + c * r ^ 2) (hi : (a : ℝ) + b * r + c * r ^ 2 < 1 + r + r ^ 2)
    (hr4 : 1 + r + r ^ 2 < 4) : (⟨a, b, c⟩ : Triple) = E 0 := by
  have hn := norm_real r hr a b c hN
  generalize hx : (a : ℝ) = x at lo hi hn
  generalize hy : (b : ℝ) * r = y at lo hi hn
  generalize hz : (c : ℝ) * r ^ 2 = z at lo hi hn
  have hq : x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x ≤ 1 := by
    by_contra! hgt
    nlinarith [mul_lt_mul_of_pos_left hgt (show 0 < x + y + z by linarith)]
  have hi4 := hi.trans hr4
  obtain ⟨ha, ha'⟩ := integral_box a 1 le_rfl (by rw [mul_one, hx]; exact box x y z lo hi4 hq)
  obtain ⟨hb, hb'⟩ := integral_box b r hr1 (by rw [hy]; exact box y z x (by linarith) (by linarith) (by linarith))
  obtain ⟨hc, hc'⟩ := integral_box c (r ^ 2) (by nlinarith) (by
    rw [hz]; exact box z x y (by linarith) (by linarith) (by linarith))
  rw [← hx, ← hy, ← hz] at hi
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [N] at hN <;> first | rfl | norm_num at hi

private lemma unit_power (r : ℝ) (hr : r ^ 3 = 2) (hr1 : 1 ≤ r) (hr4 : 1 + r + r ^ 2 < 4)
    (n : ℕ) (a b c : ℤ) (hN : N a b c = 1)
    (lo : 1 ≤ ((a : ℝ) + b * r + c * r ^ 2) * 2 ^ n)
    (hi : (a : ℝ) + b * r + c * r ^ 2 < 1 + r + r ^ 2) :
    ∃ m, (⟨a, b, c⟩ : Triple) = E m := by
  induction n generalizing a b c with
  | zero =>
    simp only [pow_zero, mul_one] at lo
    exact ⟨0, small_unit r hr hr1 a b c hN lo hi hr4⟩
  | succ n ih =>
    by_cases h1 : 1 ≤ (a : ℝ) + b * r + c * r ^ 2
    · exact ⟨0, small_unit r hr hr1 a b c hN h1 hi hr4⟩
    let A := a + 2 * b + 2 * c
    let B := a + b + 2 * c
    let C := a + b + c
    have hn : N A B C = 1 := by unfold N at *; dsimp [A, B, C]; linear_combination hN
    have he : (A : ℝ) + B * r + C * r ^ 2 = ((a : ℝ) + b * r + c * r ^ 2) * (1 + r + r ^ 2) := by
      dsimp [A, B, C]; push_cast; linear_combination -((b : ℝ) + c + c * r) * hr
    have hp : 0 < (a : ℝ) + b * r + c * r ^ 2 := by
      by_contra! hn'
      have := mul_nonpos_of_nonpos_of_nonneg hn' (show 0 ≤ (2 : ℝ) ^ (n + 1) by positivity)
      linarith
    have hl : 1 ≤ ((A : ℝ) + B * r + C * r ^ 2) * 2 ^ n := by
      rw [he]
      rw [pow_succ (2 : ℝ) n, ← mul_assoc, mul_right_comm _ ((2 : ℝ) ^ n) 2] at lo
      exact lo.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith : 2 ≤ 1 + r + r ^ 2) hp.le) (by positivity))
    have hu : (A : ℝ) + B * r + C * r ^ 2 < 1 + r + r ^ 2 := by
      rw [he]; exact mul_lt_of_lt_one_left (by positivity) (lt_of_not_ge h1)
    obtain ⟨m, hm⟩ := ih A B C hn hl hu
    refine ⟨m + 1, ?_⟩
    rw [E, ← hm]; apply triple_ext <;> simp [prodT, A, B, C] <;> ring

private lemma thue (a b : ℤ) (h : a ^ 3 + 2 * b ^ 3 = 1) (hab : a * b ≤ 0) (hb : b ≠ 0) :
    a = -1 ∧ b = 1 := by
  obtain ⟨r, ⟨hr1, _⟩, hr⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 13 / 10 by norm_num)
    (f := fun x : ℝ => x ^ 3) (by fun_prop)
    (show (2 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 3) ((13 / 10 : ℝ) ^ 3) by norm_num)
  change r ^ 3 = 2 at hr
  have hr4 : 1 + r + r ^ 2 < 4 := by nlinarith
  have hn : N a b 0 = 1 := by simpa [N] using h
  have he := norm_real r hr a b 0 hn
  simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, sub_zero] at he
  have hq : 1 ≤ (a : ℝ) ^ 2 + (b * r) ^ 2 - a * (b * r) := by
    have hbs : 1 ≤ (b : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ b ^ 2 by nlinarith [sq_pos_of_ne_zero hb])
    have hab' : (a : ℝ) * b ≤ 0 := by exact_mod_cast hab
    rw [mul_pow]
    nlinarith [sq_nonneg (a : ℝ), mul_nonpos_of_nonpos_of_nonneg hab' (by linarith : 0 ≤ r),
      one_le_mul_of_one_le_of_one_le hbs (show 1 ≤ r ^ 2 by nlinarith)]
  have hp : 0 < (a : ℝ) + b * r := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ (a : ℝ) ^ 2 + (b * r) ^ 2 - a * (b * r) by linarith)]
  have hu : (a : ℝ) + b * r ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hq hp.le]
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (1 / ((a : ℝ) + b * r)) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hp, mul_comm] at hn'
  obtain ⟨m, hm⟩ := unit_power r hr hr1 hr4 n a b 0 hn (by simpa using hn'.le) (by push_cast; nlinarith)
  rcases zero_c m (by rw [← hm]) with rfl | rfl
  · exact (hb (congrArg Triple.b hm)).elim
  · exact ⟨congrArg Triple.a hm, congrArg Triple.b hm⟩

lemma cube_factors (a b x : ℕ) (cop : a.Coprime b) (h : a * b = x ^ 3) :
    ∃ u v : ℕ, a = u ^ 3 ∧ b = v ^ 3 := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) h
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    (show b * a = x ^ 3 by rwa [mul_comm])
  exact ⟨u, v, hu, hv⟩

lemma twice_cube (a b x : ℕ) (hb : 0 < b) (hc : a.Coprime b) (he : Even b)
    (hd : a + 1 = b ∨ b + 1 = a) (h : a * b = 2 * x ^ 3) : a = 1 ∧ b = 2 := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨u, v, hu, hv⟩ := cube_factors a t x (hc.of_dvd_right ⟨2, by omega⟩) (by rw [ht] at h; nlinarith)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv; omega
  rcases hd with hd | hd
  · have h' : (-(u : ℤ)) ^ 3 + 2 * (v : ℤ) ^ 3 = 1 := by
      have : 2 * v ^ 3 = u ^ 3 + 1 := by omega
      exact_mod_cast (by linarith : (-(u : ℤ)) ^ 3 + 2 * (v : ℤ) ^ 3 = 1)
    obtain ⟨hu', hv'⟩ := thue _ _ h' (by simp; positivity) (by exact_mod_cast hv0)
    have : u = 1 := by omega
    have : v = 1 := by omega
    subst u v; simp at hu hv; omega
  · have h' : (u : ℤ) ^ 3 + 2 * (-(v : ℤ)) ^ 3 = 1 := by
      have : u ^ 3 = 2 * v ^ 3 + 1 := by omega
      exact_mod_cast (by linarith : (u : ℤ) ^ 3 + 2 * (-(v : ℤ)) ^ 3 = 1)
    obtain ⟨hu', hv'⟩ := thue _ _ h' (by simp; positivity) (by simp [hv0])
    omega

lemma cube_gap (u v : ℕ) (hu : 0 < u) (h : u ^ 3 < v ^ 3) : u ^ 3 + 2 < v ^ 3 := by
  have huv : u + 1 ≤ v := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).1 h
  nlinarith [Nat.pow_le_pow_left huv 3]

lemma cube_first (x y : ℕ) (h : x ^ 3 + 1 = y ^ 2) : x ^ 3 = 0 ∨ x ^ 3 = 8 := by
  by_cases hy : y ≤ 1
  · left
    have h1 : y ^ 2 ≤ 1 := Nat.pow_le_pow_left hy 2
    omega
  rcases Nat.even_or_odd y with he | ho
  · obtain ⟨a, ha⟩ : ∃ a, y = a + 1 := ⟨y - 1, by omega⟩
    have hodd : Odd a := by obtain ⟨k, hk⟩ := he; exact ⟨k - 1, by omega⟩
    obtain ⟨u, v, hu, hv⟩ := cube_factors a (2 + a) x
      (Nat.coprime_add_self_right.mpr hodd.coprime_two_right) (by rw [ha] at h; nlinarith)
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
    have := cube_gap u v hu0 (by omega)
    omega
  · obtain ⟨k, hk⟩ := ho
    have he : Even x := by
      rcases Nat.even_or_odd x with he | hx
      · exact he
      · obtain ⟨w, hw⟩ := (show Odd (x ^ 3) from hx.pow)
        rw [hk, hw] at h
        have : 2 * (w + 1) = 2 * (2 * k ^ 2 + 2 * k) + 1 := by nlinarith
        omega
    obtain ⟨t, ht⟩ := he
    have hp : k * (k + 1) = 2 * t ^ 3 := by rw [hk, ht] at h; nlinarith
    have hk1 : k = 1 := by
      rcases Nat.even_or_odd k with he | ho
      · have := twice_cube (k + 1) k t (by omega) (by simp) he (Or.inr rfl) (by rwa [mul_comm])
        omega
      · exact (twice_cube k (k + 1) t (by omega) (by simp) (by obtain ⟨u, hu⟩ := ho; exact ⟨u + 1, by omega⟩)
          (Or.inl rfl) hp).1
    right; rw [hk, hk1] at h; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a002760_c2.main := by
  intro n
  constructor
  · rintro ⟨(⟨a, ha⟩ | ⟨a, ha⟩), (⟨b, hb⟩ | ⟨b, hb⟩)⟩
    · left
      have hab : a + 1 ≤ b := by
        by_contra! h
        have := Nat.pow_le_pow_left (show b ≤ a by omega) 2
        omega
      have := Nat.pow_le_pow_left hab 2
      nlinarith
    · have := square_first b a (by omega)
      rw [this] at ha; left; omega
    · rw [ha]; exact cube_first a b (by omega)
    · left
      by_cases hz : a = 0
      · simp [ha, hz]
      have := cube_gap a b (by omega) (by omega)
      omega
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩⟩
    · exact ⟨Or.inr ⟨2, rfl⟩, Or.inl ⟨3, rfl⟩⟩
