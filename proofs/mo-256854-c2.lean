import OMAStatements.S_mo_256854_c2
import Mathlib

namespace W256854
open OMA.S_mo_256854_c2

private lemma sq_of_rat (q : ℚ) (k : ℤ) (h : q ^ 2 = k) : ∃ z : ℤ, q = z := by
  have : IsIntegral ℤ q := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [h]; exact isIntegral_algebraMap (x := k)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact ⟨z, by simpa using hz.symm⟩

private lemma div3 (s z : ℤ) (h : z ^ 2 = 9 * s) : ∃ z', z = 3 * z' ∧ z' ^ 2 = s := by
  have : (3 : ℤ) ∣ z := by
    have : (3 : ℤ) ∣ z ^ 2 := ⟨3 * s, by rw [h]; ring⟩
    exact Int.prime_three.dvd_of_dvd_pow this
  obtain ⟨z', rfl⟩ := this
  exact ⟨z', rfl, by nlinarith⟩

private lemma three_sq : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ^ 2 ≠ 2 * a ^ 2 * b ^ 4 := by decide
private lemma three_neg : ∀ a c : ZMod 3, a ≠ 0 → a ^ 4 ≠ - c ^ 2 := by decide

private lemma nz3 {a : ℤ} (h : ¬ (3 : ℤ) ∣ a) : ((a : ℤ) : ZMod 3) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma parA : ∀ a b w : ZMod 16, w ^ 2 = a ^ 8 - 486 * a ^ 4 * b ^ 4 + 162 * a ^ 2 * b ^ 6 - 19683 * b ^ 8 →
    8 * b = 0 ∨ (8 * a = 0 ∧ 8 * b = 0) := by decide +kernel
private lemma parB : ∀ a b w : ZMod 16, w ^ 2 = 177147 * a ^ 8 - 1458 * a ^ 4 * b ^ 4 + 2 * a ^ 2 * b ^ 6 - b ^ 8 →
    (8 * a = 0 ∧ 8 * b = 0) := by decide +kernel
private lemma parC : ∀ a b w : ZMod 16, w ^ 2 = b ^ 8 + 2 * a ^ 2 * b ^ 6 + 1458 * a ^ 4 * b ^ 4 - 177147 * a ^ 8 →
    8 * a = 0 := by decide +kernel

private lemma even16 {a : ℤ} (h : 8 * ((a : ℤ) : ZMod 16) = 0) : (2 : ℤ) ∣ a := by
  have : ((8 * a : ℤ) : ZMod 16) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  omega

/-- splitting a square into three pairwise coprime factors -/
private lemma split3 {n m q z : ℤ} (hn : 0 < n) (h1 : IsCoprime n m) (h2 : IsCoprime n q)
    (h3 : IsCoprime m q) (h : n * (m * q) = z ^ 2) (hm : m ≠ 0) :
    ∃ b a w : ℤ, n = b ^ 2 ∧ ((m = a ^ 2 ∧ q = w ^ 2) ∨ (m = -a ^ 2 ∧ q = -w ^ 2)) := by
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime (h1.mul_right h2) h
  have hb' : n = b ^ 2 := by
    rcases hb with hb | hb
    · exact hb
    · nlinarith [sq_nonneg b]
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb'; omega
  have hd : b ∣ z := by
    rw [← Int.pow_dvd_pow_iff (n := 2) (by norm_num), ← h, hb']
    exact Dvd.intro _ rfl
  obtain ⟨c, rfl⟩ := hd
  have hmq : m * q = c ^ 2 := by
    have : b ^ 2 * (m * q) = b ^ 2 * c ^ 2 := by rw [← hb', h]; rw [hb']; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hb0) this
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime h3 hmq
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime h3.symm (by rw [mul_comm]; exact hmq)
  refine ⟨b, a, w, hb', ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hm ha
  have ha2 : 0 < a ^ 2 := by positivity
  by_cases hw0 : w = 0
  · subst hw0
    have hq : q = 0 := by simpa using hw
    subst hq
    rcases ha with ha | ha
    · left; exact ⟨ha, by simp⟩
    · right; exact ⟨ha, by simp⟩
  have hw2 : 0 < w ^ 2 := by positivity
  rcases ha with ha | ha <;> rcases hw with hw | hw
  · left; exact ⟨ha, hw⟩
  · exfalso; rw [ha, hw] at hmq; nlinarith [sq_nonneg c, mul_pos ha2 hw2]
  · exfalso; rw [ha, hw] at hmq; nlinarith [sq_nonneg c, mul_pos ha2 hw2]
  · right; exact ⟨ha, hw⟩

private lemma two_not {a b : ℤ} (h : IsCoprime a b) (ha : (2 : ℤ) ∣ a) (hb : (2 : ℤ) ∣ b) : False := by
  have := h.isUnit_of_dvd' ha hb
  exact absurd (Int.isUnit_iff.mp this) (by norm_num)

private lemma cop_add {n q r k : ℤ} (h : IsCoprime n r) (e : q = r + n * k) : IsCoprime n q := by
  rw [e]; exact h.add_mul_left_right k

private lemma cop3 {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : IsCoprime n 3 :=
  ((Int.prime_three.coprime_iff_not_dvd).mpr h).symm

private lemma descent (m n z : ℤ) (hn : 0 < n) (hm : m ≠ 0) (hc : IsCoprime m n)
    (h : z ^ 2 = m * n * (9 * m ^ 4 - 54 * m ^ 2 * n ^ 2 + 2 * m * n ^ 3 - 27 * n ^ 4)) :
    (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd a (6 * b) = 1 ∧ m = a ^ 2 ∧ n = 36 * b ^ 2 ∧
          w ^ 2 = a ^ 8 - 7776 * a ^ 4 * b ^ 4 + 10368 * a ^ 2 * b ^ 6 - 5038848 * b ^ 8) ∨
    (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd (6 * a) b = 1 ∧ m = -108 * a ^ 2 ∧ n = b ^ 2 ∧
          w ^ 2 = b ^ 8 + 8 * a ^ 2 * b ^ 6 + 23328 * a ^ 4 * b ^ 4 - 45349632 * a ^ 8) := by
  have h30 : (3 : ZMod 3) = 0 := by decide
  by_cases h3n : (3 : ℤ) ∣ n
  · left
    obtain ⟨n', rfl⟩ := h3n
    have h3m : ¬ (3 : ℤ) ∣ m := by
      intro h3m
      have := hc.isUnit_of_dvd' h3m (Dvd.intro _ rfl)
      exact absurd (Int.isUnit_iff.mp this) (by norm_num)
    obtain ⟨z', rfl, hz⟩ := div3 (3 * n' * (m * (m ^ 4 - 54 * m ^ 2 * n' ^ 2 + 6 * m * n' ^ 3 - 243 * n' ^ 4))) z
      (by rw [h]; ring)
    have c1 : IsCoprime m (3 : ℤ) := cop3 h3m
    have c2 : IsCoprime m n' := hc.of_isCoprime_of_dvd_right (Dvd.intro_left _ rfl)
    obtain ⟨b, a, w, hb, hs⟩ := split3 hn hc.symm
      (q := m ^ 4 - 54 * m ^ 2 * n' ^ 2 + 6 * m * n' ^ 3 - 243 * n' ^ 4)
      (cop_add (hc.symm.pow_right (n := 4)) (k := - 18 * m ^ 2 * n' + 2 * m * n' ^ 2 - 81 * n' ^ 3) (by ring))
      (cop_add (r := -((3 : ℤ) ^ 5 * n' ^ 4)) (k := m ^ 3 - 54 * m * n' ^ 2 + 6 * n' ^ 3)
        ((c1.pow_right.mul_right c2.pow_right).neg_right) (by ring)) hz.symm hm
    obtain ⟨c, rfl⟩ : (3 : ℤ) ∣ b :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨n', hb.symm⟩
    have hn' : n' = 3 * c ^ 2 := by nlinarith
    subst hn'
    rcases hs with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · have hq' : w ^ 2 = a ^ 8 - 486 * a ^ 4 * c ^ 4 + 162 * a ^ 2 * c ^ 6 - 19683 * c ^ 8 := by
        rw [← hq]; ring
      have h2 : (2 : ℤ) ∣ c := by
        have := parA a c w (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hq')
        rcases this with h | h
        · exact even16 h
        · exact even16 h.2
      obtain ⟨b, rfl⟩ := h2
      refine ⟨a, b, w, ?_, ?_, rfl, by ring, by rw [hq']; ring⟩
      · rintro rfl; simp at hn
      · rw [← Int.isCoprime_iff_gcd_eq_one]
        have : IsCoprime (a ^ 2) ((6 * b) ^ 2) := by
          convert hc using 1; ring
        exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    · exfalso
      have := congrArg (Int.cast : ℤ → ZMod 3) hq
      refine three_neg _ (w : ZMod 3) (nz3 h3m) ?_
      push_cast at this ⊢
      rw [← this]
      have h54 : (54 : ZMod 3) = 0 := by decide
      have h6 : (6 : ZMod 3) = 0 := by decide
      have h243 : (243 : ZMod 3) = 0 := by decide
      rw [h54, h6, h243]; ring
  · right
    have n3 := nz3 h3n
    have key : ∀ (m z q : ℤ), z ^ 2 = m * n * (3 * q + 2 * m * n ^ 3) → ∃ t, m = 3 * t := by
      intro m z q h
      by_contra hcon
      have h3m : ¬ (3 : ℤ) ∣ m := hcon
      have := congrArg (Int.cast : ℤ → ZMod 3) h
      refine three_sq _ _ (z : ZMod 3) (nz3 h3m) n3 ?_
      push_cast at this ⊢
      rw [this, h30]; ring
    obtain ⟨m1, rfl⟩ := key m z (3 * m ^ 4 - 18 * m ^ 2 * n ^ 2 - 9 * n ^ 4) (by rw [h]; ring)
    obtain ⟨z1, rfl, h1⟩ := div3 (m1 * n * (243 * m1 ^ 4 - 162 * m1 ^ 2 * n ^ 2 + 2 * m1 * n ^ 3 - 9 * n ^ 4)) z
      (by rw [h]; ring)
    obtain ⟨m2, rfl⟩ := key m1 z1 (81 * m1 ^ 4 - 54 * m1 ^ 2 * n ^ 2 - 3 * n ^ 4) (by rw [h1]; ring)
    obtain ⟨z2, rfl, h2⟩ := div3 (m2 * n * (6561 * m2 ^ 4 - 486 * m2 ^ 2 * n ^ 2 + 2 * m2 * n ^ 3 - 3 * n ^ 4)) z1
      (by rw [h1]; ring)
    obtain ⟨t, rfl⟩ := key m2 z2 (2187 * m2 ^ 4 - 162 * m2 ^ 2 * n ^ 2 - n ^ 4) (by rw [h2]; ring)
    obtain ⟨z3, rfl, h3⟩ := div3 (n * (t * (177147 * t ^ 4 - 1458 * t ^ 2 * n ^ 2 + 2 * t * n ^ 3 - n ^ 4))) z2
      (by rw [h2]; ring)
    have ct : IsCoprime t n := hc.of_isCoprime_of_dvd_left ⟨27, by ring⟩
    have cn : IsCoprime n (3 : ℤ) := cop3 h3n
    obtain ⟨b, a, w, hb, hs⟩ := split3 hn ct.symm
      (q := 177147 * t ^ 4 - 1458 * t ^ 2 * n ^ 2 + 2 * t * n ^ 3 - n ^ 4)
      (cop_add (r := (3 : ℤ) ^ 11 * t ^ 4) (k := - 1458 * t ^ 2 * n + 2 * t * n ^ 2 - n ^ 3)
        (cn.pow_right.mul_right ct.symm.pow_right) (by ring))
      (cop_add (r := -(n ^ 4)) (k := 177147 * t ^ 3 - 1458 * t * n ^ 2 + 2 * n ^ 3)
        (ct.pow_right.neg_right) (by ring)) h3.symm (by rintro rfl; simp at hm)
    subst hb
    rcases hs with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · exfalso
      have hq' : w ^ 2 = 177147 * a ^ 8 - 1458 * a ^ 4 * b ^ 4 + 2 * a ^ 2 * b ^ 6 - b ^ 8 := by
        rw [← hq]; ring
      have := parB a b w (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hq')
      exact two_not ct (dvd_pow (even16 this.1) (by norm_num)) (dvd_pow (even16 this.2) (by norm_num))
    · have hq' : w ^ 2 = b ^ 8 + 2 * a ^ 2 * b ^ 6 + 1458 * a ^ 4 * b ^ 4 - 177147 * a ^ 8 := by
        have : w ^ 2 = - -w ^ 2 := by ring
        rw [this, ← hq]; ring
      have := parC a b w (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 16) hq')
      obtain ⟨c, rfl⟩ := even16 this
      refine ⟨c, b, w, ?_, ?_, by ring, rfl, by rw [hq']; ring⟩
      · rintro rfl; simp at hn
      · rw [← Int.isCoprime_iff_gcd_eq_one]
        have h1 : IsCoprime ((2 * c) ^ 2) (b ^ 2) := by
          have := ct.neg_left; rwa [neg_neg] at this
        have h1' := (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp h1
        have h2 : IsCoprime (3 : ℤ) b := (cop3 (fun hd => h3n (dvd_pow hd (by norm_num)))).symm
        have := h2.mul_left h1'
        convert this using 1; ring

private lemma part1 (x : ℚ) (hx : x ≠ 0) :
      ((∃ y : ℚ, OnCurve x y) ↔
        (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd a (6 * b) = 1 ∧ x = (a : ℚ) ^ 2 / (36 * (b : ℚ) ^ 2) ∧
          w ^ 2 = a ^ 8 - 7776 * a ^ 4 * b ^ 4 + 10368 * a ^ 2 * b ^ 6 - 5038848 * b ^ 8) ∨
        (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd (6 * a) b = 1 ∧ x = -108 * (a : ℚ) ^ 2 / (b : ℚ) ^ 2 ∧
          w ^ 2 = b ^ 8 + 8 * a ^ 2 * b ^ 6 + 23328 * a ^ 4 * b ^ 4 - 45349632 * a ^ 8)) := by
  constructor
  · rintro ⟨y, hy⟩
    unfold OnCurve at hy
    have hxe : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
      rw [Int.cast_natCast]; exact (Rat.num_div_den x).symm
    have hn : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.den_pos
    have hm : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
    have hc : IsCoprime x.num (x.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact x.reduced
    generalize x.num = m at *
    generalize (x.den : ℤ) = n at *
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : (3 * y * n ^ 3) ^ 2 =
        ((m * n * (9 * m ^ 4 - 54 * m ^ 2 * n ^ 2 + 2 * m * n ^ 3 - 27 * n ^ 4) : ℤ) : ℚ) := by
      have : (3 * y * n ^ 3) ^ 2 = 9 * n ^ 6 * y ^ 2 := by ring
      rw [this, hy, hxe]
      push_cast
      field_simp
      ring
    obtain ⟨z, hz⟩ := sq_of_rat _ _ e
    rw [hz] at e
    rcases descent m n z hn hm hc (by exact_mod_cast e) with
      ⟨a, b, w, hb, hg, h1, h2, hw⟩ | ⟨a, b, w, hb, hg, h1, h2, hw⟩
    · exact Or.inl ⟨a, b, w, hb, hg, by rw [hxe, h1, h2]; push_cast; ring, hw⟩
    · exact Or.inr ⟨a, b, w, hb, hg, by rw [hxe, h1, h2]; push_cast; ring, hw⟩
  · rintro (⟨a, b, w, hb, -, rfl, hw⟩ | ⟨a, b, w, hb, -, rfl, hw⟩)
    · have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have hw' : (w : ℚ) ^ 2 = a ^ 8 - 7776 * a ^ 4 * b ^ 4 + 10368 * a ^ 2 * b ^ 6 - 5038848 * b ^ 8 := by
        exact_mod_cast hw
      refine ⟨a * w / (6 * b) ^ 5, ?_⟩
      unfold OnCurve
      rw [div_pow, mul_pow, hw']
      field_simp
      ring
    · have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      have hw' : (w : ℚ) ^ 2 = b ^ 8 + 8 * a ^ 2 * b ^ 6 + 23328 * a ^ 4 * b ^ 4 - 45349632 * a ^ 8 := by
        exact_mod_cast hw
      refine ⟨18 * a * w / b ^ 5, ?_⟩
      unfold OnCurve
      rw [div_pow, mul_pow, hw']
      field_simp
      ring

private lemma part2 (x : ℤ) (y : ℚ) : OnCurve x y ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx : x = 0 := by
      by_contra hx
      have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
      rcases (part1 x hxq).mp ⟨y, h⟩ with ⟨a, b, w, hb, hg, h1, hw⟩ | ⟨a, b, w, hb, hg, h1, hw⟩
      · have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
        rw [eq_div_iff (by positivity)] at h1
        have h2 : x * (36 * b ^ 2) = a ^ 2 := by exact_mod_cast h1
        rw [← Int.isCoprime_iff_gcd_eq_one] at hg
        have h3 : IsCoprime (a ^ 2) (2 : ℤ) :=
          (hg.of_isCoprime_of_dvd_right ⟨3 * b, by ring⟩).pow_left
        exact two_not h3 ⟨x * 18 * b ^ 2, by rw [← h2]; ring⟩ dvd_rfl
      · have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
        rw [eq_div_iff (by positivity)] at h1
        have h2 : x * b ^ 2 = -108 * a ^ 2 := by exact_mod_cast h1
        rw [← Int.isCoprime_iff_gcd_eq_one] at hg
        have h3 : IsCoprime (b ^ 2) (3 * (6 * a) ^ 2) := by
          have h3b : IsCoprime b (3 : ℤ) := (hg.of_isCoprime_of_dvd_left ⟨2 * a, by ring⟩).symm
          exact (h3b.mul_right hg.symm.pow_right).pow_left
        have h4 : IsUnit (b ^ 2) := h3.isUnit_of_dvd' dvd_rfl ⟨-x, by linarith⟩
        have h5 : b ^ 2 = 1 := by
          rcases Int.isUnit_iff.mp h4 with h | h
          · exact h
          · nlinarith [sq_nonneg b]
        have h6 : a ≠ 0 := by
          rintro rfl
          rw [h5] at h2; simp at h2; exact hx h2
        have h7 : 1 ≤ a ^ 2 := by have : 0 < a ^ 2 := by positivity
                                  omega
        have h8 : w ^ 2 = 1 + 8 * a ^ 2 + 23328 * (a ^ 2) ^ 2 - 45349632 * (a ^ 2) ^ 4 := by
          have e8 : b ^ 8 = 1 := by rw [show b ^ 8 = (b ^ 2) ^ 4 by ring, h5]; norm_num
          have e6 : b ^ 6 = 1 := by rw [show b ^ 6 = (b ^ 2) ^ 3 by ring, h5]; norm_num
          have e4 : b ^ 4 = 1 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, h5]; norm_num
          rw [hw, e8, e6, e4]; ring
        generalize a ^ 2 = s at *
        have h9 : s ≤ s ^ 4 := le_self_pow₀ h7 (by norm_num)
        have h10 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ h7 (by norm_num)
        nlinarith [sq_nonneg w]
    subst hx
    unfold OnCurve at h
    refine ⟨rfl, ?_⟩
    simpa using h
  · rintro ⟨rfl, rfl⟩
    simp [OnCurve]

end W256854

theorem OMA.solution : type_of% @OMA.S_mo_256854_c2.main :=
  ⟨W256854.part1, W256854.part2⟩
