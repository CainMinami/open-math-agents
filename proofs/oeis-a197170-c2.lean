import OMAStatements.S_oeis_a197170_c2
import Mathlib

namespace OMA_Helpers

lemma no_sq_between (x y : ℤ) (hy : 0 ≤ y) (h1 : y^2 < x^2) (h2 : x^2 < (y+1)^2) : False := by
  have hx : x^2 = |x|^2 := (sq_abs x).symm
  rw [hx] at h1 h2
  have := abs_nonneg x
  have h3 : y < |x| := by
    by_contra h; push_neg at h; nlinarith
  have h4 : |x| < y + 1 := by
    by_contra h; push_neg at h; nlinarith
  omega

lemma key (r a P t W s : ℤ) (hr : 0 < r) (ha : 4 ≤ a) (hP : P = r*a^2+1) (hs : s = 1 ∨ s = -1)
    (ht : 0 < t) (hW : 0 < W) (hsq : ∀ x : ℤ, x^2 ≠ 4*r) (h : r*t^2 - P*W^2 = 4*s*r) :
    4*r*a^2+2 ≤ t := by
  by_contra hlt
  push_neg at hlt
  subst hP
  obtain ⟨B, rfl⟩ : ∃ B, t = a*W + B := ⟨t - a*W, by ring⟩
  have h' : W^2 - 2*r*a*B*W = r*B^2 - 4*s*r := by linear_combination -h
  have hfac : r*B*(a*W+B + a*W) = W^2 + 4*s*r := by linear_combination h
  have hB1 : 1 ≤ B := by
    by_contra hB; push_neg at hB
    rcases hs with hs | hs <;> subst hs
    · have : B ≤ 0 := by omega
      have h5 : 0 < a*W+B+a*W := by nlinarith
      nlinarith [mul_nonneg (le_of_lt hr) (le_of_lt h5)]
    · by_cases hB0 : B = 0
      · subst hB0
        exact hsq W (by nlinarith)
      · have hBm : B ≤ -1 := by omega
        have h5 : 5 ≤ a*W+B+a*W := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left (show (5:ℤ) ≤ a*W+B+a*W from h5) (le_of_lt hr)]
  have hW4 : W ≤ 4*r*a := by
    by_contra hc; push_neg at hc
    have : a*(4*r*a+1) ≤ a*W := by nlinarith
    nlinarith
  have hB2 : B ≤ 2 := by
    by_contra hc; push_neg at hc
    have h6 : r*3*(2*a*W) ≤ r*B*(a*W+B+a*W) := by
      have h7 : 0 ≤ a*W+B+a*W := by nlinarith
      have : 3*(2*a*W) ≤ B*(a*W+B+a*W) := by
        nlinarith [mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ B by omega) h7]
      nlinarith
    rcases hs with hs | hs <;> subst hs <;> nlinarith
  have hcase : B = 1 ∨ B = 2 := by omega
  rcases hcase with hB | hB <;> subst hB <;> rcases hs with hs | hs <;> subst hs
  · exact no_sq_between (W - r*a) (r*a - 1) (by nlinarith) (by nlinarith) (by nlinarith)
  · exact no_sq_between (W - r*a) (r*a) (by nlinarith) (by nlinarith) (by nlinarith)
  · have : W * (W - 4*r*a) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · have : W = 4*r*a := by omega
      subst this
      nlinarith
  · exact no_sq_between (W - 2*r*a) (2*r*a) (by nlinarith) (by nlinarith) (by nlinarith)

lemma rat_int (x : ℚ) (p : ℕ) (hp : p.Prime) (Z : ℤ) (h : x^2 * p = Z) :
    ∃ W : ℤ, (W : ℚ) = x := by
  suffices hd : x.den = 1 by
    exact ⟨x.num, by exact_mod_cast Rat.coe_int_num_of_den_eq_one hd⟩
  have hmd : x * x.den = x.num := Rat.mul_den_eq_num x
  have hq : ((x.num : ℚ))^2 * p = Z * (x.den : ℚ)^2 := by
    rw [← hmd]; linear_combination (x.den : ℚ)^2 * h
  have hz : (x.num)^2 * (p : ℤ) = Z * ((x.den : ℤ))^2 := by exact_mod_cast hq
  have hn : ((x.num.natAbs)^2 * p : ℕ) = Z.natAbs * (x.den)^2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd : (x.den)^2 ∣ (x.num.natAbs)^2 * p := ⟨Z.natAbs, by rw [hn]; ring⟩
  have hcop : Nat.Coprime ((x.den)^2) ((x.num.natAbs)^2) :=
    (Nat.Coprime.pow 2 2 x.reduced).symm
  have h2 : (x.den)^2 ∣ p := hcop.dvd_of_dvd_mul_left hdvd
  have h3 : x.den ∣ p := dvd_trans (dvd_pow_self _ two_ne_zero) h2
  rcases hp.eq_one_or_self_of_dvd _ h3 with h4 | h4
  · exact h4
  · exfalso
    rw [h4] at h2
    have := Nat.le_of_dvd hp.pos h2
    have := hp.two_le
    nlinarith

lemma minimal (r a P : ℕ) (hr : 0 < r) (ha : 4 ≤ a) (hP : P = r*a^2+1) (hPp : P.Prime)
    (hsq : ∀ x : ℤ, x^2 ≠ 4*r) (ta : ℤ) (qb : ℚ)
    (hu : OMA.S_oeis_a197170_c2.UnitData (r*P) ta qb) :
    ((4*r*a^2+2 : ℕ) : ℤ) ≤ ta ∧ ((2*a : ℕ) : ℚ) ≤ qb := by
  obtain ⟨hta, hqb, s, hs, he⟩ := hu
  push_cast at he
  have hx : (2*r*qb)^2 * (P:ℚ) = (((r:ℤ)*(ta^2 - 4*s) : ℤ) : ℚ) := by
    push_cast; linear_combination (-(r:ℚ)) * he
  obtain ⟨W, hW⟩ := rat_int (2*r*qb) P hPp _ hx
  have hWpos : 0 < W := by
    have : (0:ℚ) < W := by rw [hW]; positivity
    exact_mod_cast this
  have heq : (r:ℤ)*ta^2 - (P:ℤ)*W^2 = 4*s*r := by
    have : (((r:ℤ)*ta^2 - (P:ℤ)*W^2 : ℤ) : ℚ) = ((4*s*r : ℤ) : ℚ) := by
      push_cast; rw [hW]; linear_combination (r:ℚ)*he
    exact_mod_cast this
  have ht := key r a P ta W s (by exact_mod_cast hr) (by exact_mod_cast ha)
    (by rw [hP]; push_cast; ring) hs hta hWpos hsq heq
  refine ⟨by push_cast; exact ht, ?_⟩
  have ht' : ((4*r*a^2+2 : ℤ) : ℚ) ≤ ta := by exact_mod_cast ht
  push_cast at ht' ⊢
  have hPq : (P:ℚ) = r*a^2+1 := by rw [hP]; push_cast; ring
  have hs' : (s:ℚ) ≤ 1 := by rcases hs with h|h <;> simp [h]
  have hrq : (0:ℚ) < r := by exact_mod_cast hr
  have hpos : (0:ℚ) < 4*r*P := by rw [hPq]; positivity
  have h0 : (0:ℚ) ≤ 4*r*a^2+2 := by positivity
  have h1 : (4*r*P : ℚ) * (2*a)^2 ≤ 4*r*P*qb^2 := by
    rw [hPq] at he ⊢
    nlinarith [mul_le_mul ht' ht' h0 (le_trans h0 ht')]
  have h2 : ((2:ℚ)*a)^2 ≤ qb^2 := le_of_mul_le_mul_left h1 hpos
  by_contra hc
  push_neg at hc
  nlinarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a197170_c2.main := by
  intro n hn
  have hne : ∃ k, OMA.S_oeis_a197170_c2.Realizes n k := by
    have hn0 : 0 < n := by omega
    obtain ⟨l, hl1, hlp⟩ := Nat.exists_infinite_primes (4*n+1)
    have hl0 : 0 < l := hlp.pos
    have hcop : Nat.Coprime (4*n^3*l+1) (8*n^3*l^2) := by
      have h1 : Nat.Coprime (4*n^3*l+1) (2*n*l) := by
        have : 4*n^3*l+1 = 1 + (2*n*l)*(2*n^2) := by ring
        rw [this]
        exact (Nat.coprime_add_mul_left_left 1 (2*n*l) (2*n^2)).mpr (Nat.coprime_one_left _)
      have h2 : Nat.Coprime (4*n^3*l+1) ((2*n*l)^3) := Nat.Coprime.pow_right 3 h1
      exact Nat.Coprime.coprime_dvd_right ⟨l, by ring⟩ h2
    have hM : 8*n^3*l^2 ≠ 0 := by positivity
    obtain ⟨P, -, hPp, hPm⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hM hcop
    have hlt : 4*n^3*l+1 < 8*n^3*l^2 := by
      have hm : 1 ≤ n^3*l := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : n^3*l*1 ≤ n^3*l*l := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hmod : P % (8*n^3*l^2) = 4*n^3*l+1 := by
      rw [hPm]; exact Nat.mod_eq_of_lt hlt
    set c := P / (8*n^3*l^2) with hc
    have hPeq : P = 8*n^3*l^2*c + (4*n^3*l+1) := by
      rw [← hmod]; exact (Nat.div_add_mod P _).symm
    set j := l*(1+2*l*c) with hj
    have hPj : P = (n*j)*(2*n)^2+1 := by rw [hPeq, hj]; ring
    have hsq : ∀ x : ℤ, x^2 ≠ 4*((n*j : ℕ) : ℤ) := by
      intro x hx
      push_cast at hx
      have hlZ : Prime (l:ℤ) := Nat.prime_iff_prime_int.mp hlp
      have h1 : (l:ℤ) ∣ x^2 := ⟨4*n*(1+2*l*c), by rw [hx, hj]; push_cast; ring⟩
      obtain ⟨y, rfl⟩ := hlZ.dvd_of_dvd_pow h1
      have hl0 : (l:ℤ) ≠ 0 := by exact_mod_cast hlp.ne_zero
      have h4 : (l:ℤ) * y^2 = 4*n*(1+2*l*c) := by
        have h3 : (l:ℤ) * (l * y^2) = (l:ℤ) * (4*n*(1+2*l*c)) := by
          rw [hj] at hx; push_cast at hx; linear_combination hx
        exact mul_left_cancel₀ hl0 h3
      have h5 : (l:ℤ) ∣ 4*n*(1+2*l*c) := ⟨y^2, h4.symm⟩
      rcases hlZ.dvd_or_dvd h5 with h6 | h6
      · have h8 : l ∣ 4*n := by exact_mod_cast h6
        have := Nat.le_of_dvd (by omega) h8
        omega
      · have h9 : (l:ℤ) ∣ 2*l*c := ⟨2*c, by ring⟩
        have h10 : (l:ℤ) ∣ 1 := (dvd_add_left h9).mp h6
        have h11 : l ∣ 1 := by exact_mod_cast h10
        have := Nat.le_of_dvd one_pos h11
        have := hlp.two_le
        omega
    have hjpos : 0 < j := by rw [hj]; positivity
    have hlodd : Odd l := hlp.odd_of_ne_two (by omega)
    have hjodd : Odd j := by
      rw [hj]; exact hlodd.mul ⟨l*c, by ring⟩
    have hPodd : Odd P := by rw [hPj]; exact ⟨n*j*(2*n^2), by ring⟩
    refine ⟨(n*j)*P, ?_, ?_, ?_⟩
    · have : 2 ≤ P := hPp.two_le
      have : 2 ≤ n*j := by nlinarith
      nlinarith
    · rintro ⟨x, hx⟩
      have hk : n*j*P = (n*j*(2*n))^2 + n*j := by rw [hPj]; ring
      have hr1 : 0 < n*j := by positivity
      have hlt : n*j < 2*(n*j*(2*n)) + 1 := by nlinarith
      rcases Nat.lt_or_ge (n*j*(2*n)) x with h | h
      · have h' : n*j*(2*n) + 1 ≤ x := h
        nlinarith [Nat.mul_le_mul h' h']
      · nlinarith [Nat.mul_le_mul h h]
    · refine ⟨((4*(n*j)*(2*n)^2+2 : ℕ) : ℤ), ((2*(2*n) : ℕ) : ℚ), ?_, ?_, ?_⟩
      · refine ⟨by positivity, by positivity, 1, Or.inl rfl, ?_⟩
        rw [hPj]; push_cast; ring
      · intro ta qb hu
        obtain ⟨h1, h2⟩ := OMA_Helpers.minimal (n*j) (2*n) P (by positivity) (by omega) hPj hPp
          hsq ta qb hu
        have h1' : ((((4*(n*j)*(2*n)^2+2 : ℕ) : ℤ)) : ℝ) ≤ (ta:ℝ) := by exact_mod_cast h1
        have h2' : ((((2*(2*n) : ℕ) : ℚ)) : ℝ) ≤ (qb:ℝ) := by exact_mod_cast h2
        have := Real.sqrt_nonneg (((n*j*P : ℕ)) : ℝ)
        nlinarith [mul_le_mul_of_nonneg_right h2' this]
      · rw [Rat.num_natCast, Int.natAbs_natCast]
        have hc4 : Nat.Coprime (j*P) 4 := by
          have : Nat.Coprime (j*P) 2 := Nat.coprime_two_right.mpr (hjodd.mul hPodd)
          simpa using this.pow_right 2
        rw [show n*j*P = n*(j*P) by ring, show 2*(2*n) = n*4 by ring, Nat.gcd_mul_left, hc4]
        simp
  obtain ⟨k, hk⟩ := hne
  have hS : ({m | OMA.S_oeis_a197170_c2.Realizes n m} : Set ℕ).Nonempty := ⟨k, hk⟩
  exact ⟨_, Nat.sInf_mem hS, fun m hm => Nat.sInf_le hm⟩
