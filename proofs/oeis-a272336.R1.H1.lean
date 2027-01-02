-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a272336_R1
import Mathlib

namespace ThreeSquares

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

/-- Reduction of a positive definite binary form. -/
theorem bred (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s a b c : ℤ, p * s - q * r = 1 ∧
      (∀ x y : ℤ, A * (p * x + q * y) ^ 2 + 2 * B * (p * x + q * y) * (r * x + s * y) +
        C * (r * x + s * y) ^ 2 = a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ∧
      a * c - b ^ 2 = A * C - B ^ 2 ∧ 0 < a ∧ -a ≤ 2 * b ∧ 2 * b ≤ a ∧ a ≤ c := by
  obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
  obtain ⟨c, e⟩ : ∃ c, c = A * k ^ 2 - 2 * B * k + C := ⟨_, rfl⟩
  have h : A * c - (B - k * A) ^ 2 = A * C - B ^ 2 := by subst e; ring
  by_cases hc : A ≤ c
  · exact ⟨1, -k, 0, 1, A, B - k * A, c, by ring, fun x y => by subst e; ring, h, hA, hk1, hk2, hc⟩
  have hc0 : 0 < c := by nlinarith [sq_nonneg (B - k * A)]
  obtain ⟨p, q, r, s, a, b, c', hd, he, hdet, h'⟩ := bred c (k * A - B) A hc0 (by linarith)
  refine ⟨-r - k * p, -s - k * q, p, q, a, b, c', by linear_combination hd, fun x y => ?_,
    by linear_combination hdet + h, h'⟩
  subst e
  linear_combination he x y
termination_by A.toNat
decreasing_by omega

/-- A positive definite ternary form of determinant one takes only sums of three squares. -/
theorem tern (a11 a12 a13 a22 a23 a33 x y z : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
    (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
    ∃ u v w : ℤ, a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z +
      2 * a23 * y * z = u ^ 2 + v ^ 2 + w ^ 2 := by
  obtain ⟨p, q, r, s, A, B, C, hd, he, hdet, hpos, hl, hu, hle⟩ :=
    bred (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2
      (h1.trans_eq (by linear_combination (-a11) * h3))
  replace hdet : A * C - B ^ 2 = a11 := by linear_combination hdet + a11 * h3
  have hb : 3 * A ^ 2 ≤ 4 * a11 := by
    nlinarith [mul_le_mul_of_nonneg_left hle hpos.le, sq_le_sq' hl hu]
  obtain ⟨X, Z, hy, hz⟩ : ∃ X Z, y = p * X + q * Z ∧ z = r * X + s * Z :=
    ⟨s * y - q * z, p * z - r * y, by linear_combination (-y) * hd, by linear_combination (-z) * hd⟩
  by_cases hone : a11 = 1
  · obtain rfl : A = 1 := by nlinarith
    obtain rfl : B = 0 := by omega
    obtain rfl : C = 1 := by linarith
    refine ⟨x + a12 * y + a13 * z, X, Z, ?_⟩
    subst hone hy hz
    linear_combination he X Z
  have hge : 2 ≤ a11 := by omega
  obtain ⟨k, hk1, hk2⟩ := round_exists a11 (a12 * p + a13 * r) h1
  obtain ⟨b, eb⟩ : ∃ b, b = a12 * p + a13 * r - k * a11 := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 -
      2 * k * (a12 * p + a13 * r) + k ^ 2 * a11 := ⟨_, rfl⟩
  rw [← eb] at hk1 hk2
  have hm : c * a11 - b ^ 2 = A := by subst eb ec; linear_combination he 1 0
  have hc : 0 < c := pos_of_mul_pos_left (b := a11) (by nlinarith [sq_nonneg b]) h1.le
  have hlt : c < a11 := by
    by_contra h
    have : 3 * a11 ≤ 2 * A := by
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp h) h1.le, sq_le_sq' hk1 hk2]
    nlinarith
  obtain ⟨u, v, w, h⟩ := tern c b (a22 * p * q + a23 * (p * s + q * r) + a33 * r * s -
      k * (a12 * q + a13 * s)) a11 (a12 * q + a13 * s) (a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2)
    X (x + k * X) Z hc (hm ▸ hpos) (by
      subst eb ec
      linear_combination (p * s - q * r) ^ 2 * h3 + (p * s - q * r + 1) * hd)
  refine ⟨u, v, w, ?_⟩
  subst eb ec hy hz
  linear_combination h
termination_by a11.toNat
decreasing_by omega

open scoped NumberTheorySymbols

lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨x.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

/-- First reciprocity computation: `p` and `d` both `1` mod `4`, `p = -1` mod `d`. -/
lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have h3 : J((p : ℤ) | d) = J(-1 | d) := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by
    simpa using Int.natCast_dvd_natCast.mpr hdvd)).symm
  rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd, h3, jacobiSym.at_neg_one hdodd,
    ZMod.χ₄_nat_one_mod_four hd4]
  rfl

/-- Second reciprocity computation. -/
lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := by
    have h : J(-2 * (p : ℤ) | d) = J(1 | d) := jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr (by
      simpa [add_comm] using Int.natCast_dvd_natCast.mpr hdvd))
    rwa [jacobiSym.mul_left, jacobiSym.at_neg_two hdodd, jacobiSym.one_left,
      ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega), if_pos (by omega), one_mul] at h
  rw [jacobiSym.neg _ hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]
    rfl
  · rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four (by omega) hp4, hpd]
    rfl

/-- Dirichlet in the shape we need. -/
lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  exact ⟨p, p / (4 * N), hp, by rw [← Nat.mod_eq_of_modEq hmod hlt, Nat.div_add_mod]⟩

/-- Coprimality from a linear relation. -/
lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  zify at h
  exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right 2).mul_right
    (Nat.isCoprime_iff_coprime.mp ⟨-a, b, by linear_combination -h⟩)

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ)
    (h : (p : ℤ) ∣ b0 ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  obtain ⟨b, hb2, hb⟩ : ∃ b : ℤ, Odd b ∧ (p : ℤ) ∣ b ^ 2 + d := by
    rcases Int.even_or_odd b0 with h0 | h1
    · refine ⟨b0 + p, h0.add_odd (by exact_mod_cast Nat.odd_iff.mpr hp2), ?_⟩
      rw [show (b0 + p) ^ 2 + (d : ℤ) = b0 ^ 2 + d + p * (2 * b0 + p) by ring]
      exact dvd_add h (dvd_mul_right _ _)
    · exact ⟨b0, h1, h⟩
  refine ⟨b, IsCoprime.mul_dvd ?_ (hb2.pow.add_odd (by exact_mod_cast Nat.odd_iff.mpr hd)).two_dvd hb⟩
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2))

lemma pack (d N m : ℕ) (b : ℤ) (hm : 0 < m) (h : d * N = m + 1) (hb : (m : ℤ) ∣ b ^ 2 + d) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  have e : (d : ℤ) * N - 1 = m := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast h
  refine ⟨d, b, ?_, by rw [e]; exact_mod_cast hm, by rw [e]; exact hb⟩
  exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; omega : d ≠ 0)

/-- The odd case, uniformly in the auxiliary data. -/
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega)
    (coprime_four_mul N r 2 c (by omega) hrel) hlt
  have hp4 : p % 4 = r % 4 := by rw [hpeq, mul_assoc, Nat.mul_add_mod]
  have hdN : (8 * j + c) * N = 2 * p + 1 := by rw [hpeq]; linear_combination -hrel
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p (8 * j + c) hp
    (jacobi_case_two p (8 * j + c) (by omega) ⟨N, hdN.symm⟩)
  obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
  exact pack _ _ (2 * p) b (by have := hp.pos; omega) hdN (by exact_mod_cast hb)

/-- The case `N = 2` mod `4`. -/
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega)
    (coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)) (by omega)
  have hp4 : p % 4 = 1 := by rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : (4 * j + 1) * (r + 1) = p + 1 := by rw [hpeq]; ring
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p (4 * j + 1) hp
    (jacobi_case_one p (4 * j + 1) hp4 (by omega) ⟨r + 1, hdN.symm⟩)
  exact pack _ _ p b hp.pos hdN hb

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a272336_R1.H1 := by
  intro n h4 h8
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact ⟨1, 0, 0, rfl⟩
  obtain ⟨d, b, hd, hdn, a, ha⟩ : ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
    obtain h | h | h : n % 4 = 2 ∨ n % 8 = 3 ∨ (n % 8 = 1 ∨ n % 8 = 5) := by omega
    · exact ThreeSquares.arith_even n h
    · exact ThreeSquares.arith_odd n ((n - 1) / 2) 1 hn (by omega) (by omega) (by omega) (by omega)
    · exact ThreeSquares.arith_odd n ((3 * n - 1) / 2) 3 hn (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u, v, w, h⟩ := ThreeSquares.tern a b 1 (d * n - 1) 0 n 0 0 1 (by nlinarith [sq_nonneg b])
    (hd.trans_eq (by linear_combination ha)) (by linear_combination (-(n : ℤ)) * ha)
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
  zify
  simp only [sq_abs]
  linear_combination h
