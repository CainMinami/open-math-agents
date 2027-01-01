import OMAStatements.S_mo_431405_c2
import Mathlib

namespace PA431405

lemma natAbs_lt_of {u a : ℤ} (h : |u| < |a|) : u.natAbs < a.natAbs := by
  have := Int.abs_eq_natAbs u; have := Int.abs_eq_natAbs a; omega

/-- Fermat: a fourth power is not the sum of a nonzero fourth power and a nonzero square. -/
lemma quartic (N : ℕ) : ∀ a b c : ℤ, a.natAbs < N → b ≠ 0 → c ≠ 0 → a ^ 4 ≠ b ^ 4 + c ^ 2 := by
  induction N with
  | zero => intro a b c h; omega
  | succ N ih =>
    intro a b c hN hb hc h
    have ha : a ≠ 0 := by
      rintro rfl
      have : 0 < b ^ 4 := by positivity
      have : 0 < c ^ 2 := by positivity
      norm_num at h; omega
    by_cases hg : Int.gcd a b = 1
    swap
    · obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
      obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
      have hg0 : Int.gcd a b ≠ 0 := fun e => ha (Int.gcd_eq_zero_iff.1 e).1
      generalize Int.gcd a b = g at *
      have hg0' : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
      have hd : ((g : ℤ) ^ 2) ^ 2 ∣ c ^ 2 := ⟨a' ^ 4 - b' ^ 4, by
        have : c ^ 2 = a ^ 4 - b ^ 4 := by linarith
        rw [this, ha', hb']; ring⟩
      obtain ⟨c', hc'⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hd
      have hlt : a'.natAbs < N := by
        have h1 : a.natAbs = g * a'.natAbs := by rw [ha', Int.natAbs_mul]; simp
        have h2 : a'.natAbs ≠ 0 := by
          intro e; rw [e] at h1; simp at h1; exact ha h1
        have h3 : 2 * a'.natAbs ≤ g * a'.natAbs := Nat.mul_le_mul_right _ (by omega)
        omega
      refine ih a' b' c' hlt (by rintro rfl; simp at hb'; exact hb hb')
        (by rintro rfl; simp at hc'; exact hc hc') ?_
      have h4 : (g : ℤ) ^ 4 * a' ^ 4 = (g : ℤ) ^ 4 * (b' ^ 4 + c' ^ 2) := by
        rw [ha', hb', hc'] at h; linear_combination h
      exact mul_left_cancel₀ (pow_ne_zero 4 hg0') h4
    have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hg
    have hbc : IsCoprime b c := by
      have h1 : IsCoprime (b ^ 4) (c ^ 2) := by
        have h2 : IsCoprime (b ^ 4) (a ^ 4) := hab.symm.pow
        have h3 : c ^ 2 = a ^ 4 + b ^ 4 * (-1) := by linarith
        rw [h3]; exact h2.add_mul_left_right (-1)
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 h1
    have hapos : 0 < a ^ 2 := by positivity
    have pt : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
      unfold PythagoreanTriple; linear_combination -h
    have hcop : Int.gcd (b ^ 2) c = 1 := Int.isCoprime_iff_gcd_eq_one.1 hbc.pow_left
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · -- `b` even
      have hc2 : c % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one c with e | e
        · exfalso
          have h1 := hbc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hb2) (Int.dvd_of_emod_eq_zero e)
          rw [Int.isUnit_iff] at h1; omega
        · exact e
      obtain ⟨m, n, -, h2, h3, h4, h5, -⟩ := PythagoreanTriple.coprime_classification'
        pt.symm (by rw [Int.gcd_comm]; exact hcop) hc2 hapos
      obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero hb2
      -- the core, for `m` even
      have core : ∀ m n : ℤ, b ^ 2 = 2 * m * n → a ^ 2 = m ^ 2 + n ^ 2 → Int.gcd m n = 1 → m % 2 = 0 →
          n % 2 = 1 → False := by
        intro m n h2 h3 h4 hm hn
        obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero hm
        have hen : e * n = d ^ 2 := by
          rw [hd, he] at h2; nlinarith
        have hcen : IsCoprime e n := by
          have := Int.isCoprime_iff_gcd_eq_one.2 h4
          rw [he] at this; exact this.of_mul_left_right
        have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hb hd
        obtain ⟨r, hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcen) hen
        obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.1 hcen.symm)
          (by rw [mul_comm]; exact hen)
        have hr0 : r ≠ 0 := by
          rintro rfl; have : e = 0 := by simpa using hr
          rw [this] at hen; simp at hen; exact hd0 (eq_zero_of_pow_eq_zero hen.symm)
        have hs0 : s ≠ 0 := by
          rintro rfl; have : n = 0 := by simpa using hs
          omega
        have he2 : e ^ 2 = r ^ 4 := by rcases hr with h | h <;> rw [h] <;> ring
        have hn2 : n ^ 2 = s ^ 4 := by rcases hs with h | h <;> rw [h] <;> ring
        have hrs : IsCoprime s r := by
          have h1 : IsCoprime (n ^ 2) (e ^ 2) := hcen.symm.pow
          rw [he2, hn2] at h1
          exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 h1
        have hsodd : s % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one s with e1 | e1
          · exfalso
            obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero e1
            have : n % 2 = 0 := by
              apply Int.emod_eq_zero_of_dvd
              rcases hs with h | h
              · exact ⟨2 * z ^ 2, by rw [h, hz]; ring⟩
              · exact ⟨-(2 * z ^ 2), by rw [h, hz]; ring⟩
            omega
          · exact e1
        have hs2odd : s ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hsodd]; rfl
        have hc2r : IsCoprime (s ^ 2) (2 * r ^ 2) := by
          refine IsCoprime.mul_right ?_ hrs.pow
          refine ⟨1, -(s ^ 2 / 2), ?_⟩
          have := Int.emod_add_mul_ediv (s ^ 2) 2
          linarith
        have pt2 : PythagoreanTriple (s ^ 2) (2 * r ^ 2) |a| := by
          unfold PythagoreanTriple
          rw [abs_mul_abs_self]
          rw [he] at h3
          linear_combination -h3 - 4 * he2 - hn2
        obtain ⟨p, q, k1, k2, k3, k4, -, -⟩ := PythagoreanTriple.coprime_classification' pt2
          (Int.isCoprime_iff_gcd_eq_one.1 hc2r) hs2odd (abs_pos.2 ha)
        have hpq : p * q = r ^ 2 := by linarith
        have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hr0 (eq_zero_of_pow_eq_zero hpq.symm)
        obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one k4 hpq
        obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact k4) (by rw [mul_comm]; exact hpq)
        have hp2 : p ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
        have hq2 : q ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
        have hv0 : v ≠ 0 := by
          rintro rfl; apply hq0; simpa using hv
        refine ih u v s ?_ hv0 hs0 (by rw [← hp2, ← hq2]; linarith)
        have hlt : |u| < |a| := by
          have h1 : 0 < q ^ 2 := by positivity
          have h2 : |u| ≤ u ^ 4 := by
            have e : u ^ 4 = |u| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
            rw [e]
            rcases eq_or_ne u 0 with h | h
            · simp [h]
            · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
          linarith
        have := natAbs_lt_of hlt
        omega
      rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact core m n h2 h3 h4 h5 h6
      · exact core n m (by linarith) (by linarith) (by rw [Int.gcd_comm]; exact h4) h6 h5
    · -- `b` odd
      have hb2' : b ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hb2]; rfl
      obtain ⟨m, n, h1, h2, h3, -, -, -⟩ := PythagoreanTriple.coprime_classification' pt hcop hb2' hapos
      have hn : n ≠ 0 := by rintro rfl; simp at h2; exact hc h2
      refine ih m n (a * b) ?_ hn (mul_ne_zero ha hb) ?_
      · have : |m| < |a| := by
          rw [← sq_lt_sq]
          have : 0 < n ^ 2 := by positivity
          linarith
        have := natAbs_lt_of this
        omega
      · rw [mul_pow, h1, h3]; ring

lemma param (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x y : ℚ) :
    x ^ a - y ^ b = 1 ↔ ∃ (P Q : ℤ) (T : ℕ), 0 < T ∧ IsCoprime P (T : ℤ) ∧ IsCoprime Q (T : ℤ) ∧
      P ^ a - Q ^ b = (T : ℤ) ^ Nat.lcm a b ∧
      x = P / (T : ℚ) ^ (b / Nat.gcd a b) ∧ y = Q / (T : ℚ) ^ (a / Nat.gcd a b) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have e1 : b / Nat.gcd a b * a = Nat.lcm a b := by
    rw [Nat.lcm, mul_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  have e2 : a / Nat.gcd a b * b = Nat.lcm a b := by
    rw [Nat.lcm, Nat.mul_comm a b, mul_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_left a b)]
  have pa : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have pb : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  constructor
  · intro h
    have hd : x.den ^ a = y.den ^ b := by
      have h1 : x ^ a = y ^ b + ((1 : ℤ) : ℚ) := by push_cast; linarith
      have h2 := congrArg Rat.den h1
      rwa [Rat.add_intCast_den, Rat.den_pow, Rat.den_pow] at h2
    have hd2 : x.den ^ (a / Nat.gcd a b) = y.den ^ (b / Nat.gcd a b) := by
      apply Nat.pow_left_injective hg.ne'
      change (_ ^ _) ^ _ = (_ ^ _) ^ _
      rw [← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b), hd]
    obtain ⟨T, t1, t2⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (Nat.coprime_div_gcd_div_gcd hg) hd2
    have hT : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h0 | h0
      · rw [h0, zero_pow pb.ne'] at t1; exact absurd t1 x.den_nz
      · exact h0
    have hT' : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
    have x1 : x = x.num / (T : ℚ) ^ (b / Nat.gcd a b) := by
      have := (Rat.num_div_den x).symm
      rw [t1] at this; exact_mod_cast this
    have y1 : y = y.num / (T : ℚ) ^ (a / Nat.gcd a b) := by
      have := (Rat.num_div_den y).symm
      rw [t2] at this; exact_mod_cast this
    have cop : ∀ (z : ℚ) (n : ℕ), 0 < n → z.den = T ^ n → IsCoprime z.num (T : ℤ) := by
      intro z n hn hz
      have h1 : IsCoprime z.num (z.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 z.reduced
      rw [hz] at h1; push_cast at h1
      exact (IsCoprime.pow_right_iff hn).1 h1
    refine ⟨x.num, y.num, T, hT, cop x _ pb t1, cop y _ pa t2, ?_, x1, y1⟩
    rw [x1, y1, div_pow, div_pow, ← pow_mul, ← pow_mul, e1, e2, div_sub_div_same,
      div_eq_one_iff_eq (pow_ne_zero _ hT')] at h
    exact_mod_cast h
  · rintro ⟨P, Q, T, hT, -, -, h, rfl, rfl⟩
    have hT' : (T : ℚ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, e1, e2, div_sub_div_same, div_eq_one_iff_eq (pow_ne_zero _ hT')]
    exact_mod_cast h

lemma flt {n a b : ℕ} (hn : FermatLastTheoremFor n) (ha : n ∣ a) (hb : n ∣ b) (x y : ℚ)
    (h : x ^ a - y ^ b = 1) : x * y = 0 := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  by_contra hc
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 hc
  refine fermatLastTheoremFor_iff_rat.1 hn (y ^ b) 1 (x ^ a) (pow_ne_zero _ hy) one_ne_zero (pow_ne_zero _ hx) ?_
  rw [← pow_mul, ← pow_mul, mul_comm b, mul_comm a, one_pow]; linarith

lemma case24 (x y : ℚ) (h : x ^ 2 - y ^ 4 = 1) : x * y = 0 := by
  obtain ⟨P, Q, T, hT, -, -, h1, h2, h3⟩ := (param 2 4 (by norm_num) (by norm_num) x y).1 h
  by_contra hc
  have hQ : Q ≠ 0 := by rintro rfl; apply hc; rw [h3]; simp
  have hl : Nat.lcm 2 4 = 4 := by decide
  rw [hl] at h1
  exact not_fermat_42 hQ (by exact_mod_cast hT.ne' : (T : ℤ) ≠ 0) (c := P) (by linarith)

lemma case42 (x y : ℚ) (h : x ^ 4 - y ^ 2 = 1) : x * y = 0 := by
  obtain ⟨P, Q, T, hT, -, -, h1, h2, h3⟩ := (param 4 2 (by norm_num) (by norm_num) x y).1 h
  by_contra hc
  have hQ : Q ≠ 0 := by rintro rfl; apply hc; rw [h3]; simp
  have hl : Nat.lcm 4 2 = 4 := by decide
  rw [hl] at h1
  exact quartic _ P T Q (Nat.lt_succ_self _) (by exact_mod_cast hT.ne') hQ (by linarith)

lemma descend {m n a b : ℕ} (key : ∀ x y : ℚ, x ^ m - y ^ n = 1 → x * y = 0) (ha : m ∣ a) (hb : n ∣ b)
    (x y : ℚ) (h : x ^ a - y ^ b = 1) : x * y = 0 := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [mul_comm m, mul_comm n, pow_mul, pow_mul] at h
  rcases mul_eq_zero.1 (key _ _ h) with e | e
  · rw [eq_zero_of_pow_eq_zero e, zero_mul]
  · rw [eq_zero_of_pow_eq_zero e, mul_zero]

end PA431405

open PA431405 in
theorem OMA.solution : type_of% @OMA.S_mo_431405_c2.main := by
  intro a b ha hb
  refine ⟨param a b ha hb, fun h => flt h (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b), ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩)
  · exact flt fermatLastTheoremThree h1 h2
  · exact descend case42 h3 h2
  · exact descend case24 h1 h3
