-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a273278_R1
import Mathlib

namespace ThreeSquares

open scoped NumberTheorySymbols

/-- Value of the binary form at the vector (p, r). -/
def bA (A B C p r : ℤ) : ℤ := A * p ^ 2 + 2 * B * p * r + C * r ^ 2

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

/-- A minimal primitive value of a positive definite binary form is small. -/
theorem bred (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s a : ℤ, p * s - q * r = 1 ∧ a = bA A B C p r ∧ 0 < a ∧
      3 * a ^ 2 ≤ 4 * (A * C - B ^ 2) := by
  obtain ⟨⟨p, r⟩, ⟨s, t, h⟩, hmin⟩ :=
    (measure fun v : ℤ × ℤ => (bA A B C v.1 v.2).toNat).wf.has_min
      {v | IsCoprime v.1 v.2} ⟨(1, 0), isCoprime_one_left⟩
  obtain ⟨a, ha⟩ : ∃ a, a = bA A B C p r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = C * r * s + B * (p * s - t * r) - A * p * t := ⟨_, rfl⟩
  have e (k : ℤ) : a * bA A B C (-t - k * p) (s - k * r) = (b - k * a) ^ 2 + (A * C - B ^ 2) := by
    subst ha hb
    simp only [bA]
    linear_combination (A * C - B ^ 2) * (s * p + t * r + 1) * h
  have hpos : 0 < a := by
    have h1 : 0 ≤ A * a := by
      rw [ha, bA]; nlinarith [sq_nonneg (A * p + B * r), mul_nonneg hD.le (sq_nonneg r)]
    refine (nonneg_of_mul_nonneg_right h1 hA).lt_of_ne' fun h0 => ?_
    have := e 0
    rw [h0] at this
    nlinarith
  obtain ⟨k, hk1, hk2⟩ := round_exists a b hpos
  have hm : (bA A B C p r).toNat ≤ (bA A B C (-t - k * p) (s - k * r)).toNat :=
    Nat.le_of_not_lt (hmin (-t - k * p, s - k * r) ⟨-r, p, by linear_combination h⟩)
  rw [← ha] at hm
  refine ⟨p, -t - k * p, r, s - k * r, a, by linear_combination h, ha, hpos, ?_⟩
  linarith [mul_le_mul_of_nonneg_left (by omega : a ≤ bA A B C (-t - k * p) (s - k * r)) hpos.le,
    sq_le_sq' hk1 hk2, e k]

/-- Positive ternary forms of determinant one only take values which are sums of three squares. -/
theorem tern : ∀ n : ℕ, ∀ a11 a12 a13 a22 a23 a33 x y z : ℤ, a11 ≤ n → 0 < a11 →
    0 < a11 * a22 - a12 ^ 2 →
    a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
    ∃ u v w : ℤ, a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z +
      2 * a23 * y * z = u ^ 2 + v ^ 2 + w ^ 2 := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a11 a12 a13 a22 a23 a33 x y z hn h1 h2 h3
    have hD : (a11 * a22 - a12 ^ 2) * (a11 * a33 - a13 ^ 2) - (a11 * a23 - a12 * a13) ^ 2 =
        a11 := by linear_combination a11 * h3
    obtain ⟨p, q, r, s, A, hd, hA, hpos, hb⟩ :=
      bred (a11 * a22 - a12 ^ 2) (a11 * a23 - a12 * a13) (a11 * a33 - a13 ^ 2) h2 (by omega)
    rw [hD] at hb
    obtain ⟨k, hk1, hk2⟩ := round_exists a11 (a12 * p + a13 * r) h1
    obtain ⟨c, hc⟩ : ∃ c, c = a12 * p + a13 * r - k * a11 := ⟨_, rfl⟩
    obtain ⟨d, hd'⟩ : ∃ d, d = a22 * p ^ 2 + 2 * a23 * p * r + a33 * r ^ 2 -
        2 * k * (a12 * p + a13 * r) + k ^ 2 * a11 := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = a22 * p * q + a23 * (p * s + q * r) + a33 * r * s -
        k * (a12 * q + a13 * s) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, f = a12 * q + a13 * s := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = a22 * q ^ 2 + 2 * a23 * q * s + a33 * s ^ 2 := ⟨_, rfl⟩
    rw [← hc] at hk1 hk2
    have hminor : d * a11 - c ^ 2 = A := by
      subst hA hc hd'; simp only [bA]; ring
    have hdet : d * a11 * g + 2 * c * e * f - d * f ^ 2 - a11 * e ^ 2 - g * c ^ 2 = 1 := by
      subst hc hd' he hf hg
      linear_combination (p * s - q * r) ^ 2 * h3 + (p * s - q * r + 1) * hd
    have hdpos : 0 < d := pos_of_mul_pos_left (b := a11) (by linarith [sq_nonneg c]) h1.le
    suffices ∀ X Y Z : ℤ, ∃ u v w : ℤ, d * X ^ 2 + a11 * Y ^ 2 + g * Z ^ 2 + 2 * c * X * Y +
        2 * e * X * Z + 2 * f * Y * Z = u ^ 2 + v ^ 2 + w ^ 2 by
      obtain ⟨u, v, w, h⟩ := this (s * y - q * z) (x + k * (s * y - q * z)) (p * z - r * y)
      refine ⟨u, v, w, ?_⟩
      subst hc hd' he hf hg
      linear_combination h + (-(a22 * y ^ 2 + a33 * z ^ 2 + 2 * a23 * y * z) * (p * s - q * r + 1) -
        2 * a12 * x * y - 2 * a13 * x * z) * hd
    intro X Y Z
    by_cases hone : a11 = 1
    · have : A = 1 := by nlinarith only [hb, hone, hpos]
      have hc0 : c = 0 := by omega
      have hd1 : d = 1 := by rw [hone, hc0] at hminor; omega
      subst hone hc0 hd1
      exact ⟨X + e * Z, Y + f * Z, Z, by linear_combination Z ^ 2 * hdet⟩
    · have : d < a11 := by
        by_contra h
        rw [not_lt] at h
        have h4 : 3 * a11 ^ 2 ≤ 4 * A := by
          linarith [mul_le_mul_of_nonneg_right h h1.le, sq_le_sq' hk1 hk2]
        have h5 : 2 ≤ a11 := by omega
        have : 3 ≤ A := by nlinarith only [h4, h5]
        nlinarith only [mul_le_mul_of_nonneg_right this hpos.le, h4, h5, hb]
      exact ih d c e a11 f g X Y Z (by omega) hdpos (by omega) hdet

/-- A square root of `-d` modulo a prime where the Jacobi symbol is one. -/
lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast at hx ⊢
  linear_combination -hx

/-- Dirichlet in the shape we need. -/
lemma prime_prog (N r a b : ℕ) (hN : 0 < N) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  have hN' : r.Coprime N :=
    .coprime_dvd_right (Dvd.intro_left b h.symm) (by simp : r.Coprime (a * r + 1))
  have h4 : r.Coprime 4 := .pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
  obtain ⟨p, hlt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq r (by omega : 4 * N ≠ 0) (h4.mul_right hN')
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
  exact ⟨p, j, hp, by omega⟩

/-- The odd case, uniformly in the auxiliary data. -/
lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3)) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨p, j, hp, hpj⟩ := prime_prog N r 2 c (by omega) (by omega) hrel
  obtain ⟨d, hd⟩ : ∃ d, d = 8 * j + c := ⟨_, rfl⟩
  have hp4 : p % 4 = r % 4 := by rw [hpj, mul_assoc, Nat.mul_add_mod]
  have hd8 : d % 8 = c % 8 := by rw [hd, Nat.mul_add_mod]
  have hdN : (d : ℤ) * N - 1 = 2 * p := by
    have : d * N = 2 * p + 1 := by subst hd hpj; linear_combination -hrel
    rw [sub_eq_iff_eq_add]; exact_mod_cast this
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpd : J((p : ℤ) | d) = 1 := by
    have h3 : J(2 * (p : ℤ) | d) = J(-1 | d) :=
      jacobiSym.mod_left' (Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨N, by linear_combination -hdN⟩))
    rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
    obtain h | h : d % 8 = 1 ∨ d % 8 = 3 := by omega
    all_goals simpa [h, show d % 2 = 1 by omega, show d % 4 = d % 8 % 4 by omega] using h3
  have hjac : J(-(d : ℤ) | p) = 1 := by
    rw [jacobiSym.neg _ hpodd]
    obtain ⟨h, -⟩ | ⟨h, h'⟩ := hres
    · rw [ZMod.χ₄_nat_one_mod_four (by omega),
        ← jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) hdodd, hpd, mul_one]
    · rw [ZMod.χ₄_nat_three_mod_four (by omega), jacobiSym.quadratic_reciprocity_three_mod_four
        (by omega : d % 4 = 3) (by omega : p % 4 = 3), hpd]; rfl
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p d hp hjac
  refine ⟨d, b + p * (b + d), by omega, hdN ▸ ⟨by have := hp.pos; omega,
    IsCoprime.mul_dvd ⟨-(p / 2), 1, by omega⟩ ?_ ?_⟩⟩
  · convert dvd_add (even_iff_two_dvd.mp (Int.even_mul_pred_self (b + p * (b + d))))
      (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ p + 1) (b + d)) using 1; ring
  · convert dvd_add hb (dvd_mul_right (p : ℤ) ((b + d) * (2 * b + p * (b + d)))) using 1; ring

/-- The case `N = 2` mod `4`. -/
lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  obtain ⟨p, j, hp, hpj⟩ := prime_prog (r + 1) r 1 1 (by omega) (by omega) (by ring)
  have hp4 : p % 4 = 1 := by rw [hpj, mul_assoc, Nat.mul_add_mod]; omega
  have hdN : ((4 * j + 1 : ℕ) : ℤ) * (r + 1 : ℕ) - 1 = p := by rw [hpj]; push_cast; ring
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hjac : J(-((4 * j + 1 : ℕ) : ℤ) | p) = 1 := by
    have h3 : J((p : ℤ) | 4 * j + 1) = J(-1 | 4 * j + 1) := jacobiSym.mod_left'
      (Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨(r + 1 : ℕ), by linear_combination -hdN⟩))
    rw [jacobiSym.neg _ hpodd, ZMod.χ₄_nat_one_mod_four hp4,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hpodd, h3,
      jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four (by omega)]
    rfl
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p _ hp hjac
  exact ⟨(4 * j + 1 : ℕ), b, by positivity, hdN ▸ ⟨by exact_mod_cast hp.pos, hb⟩⟩

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a273278_R1.H1 := by
  intro n h4 h8
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact ⟨1, 0, 0, rfl⟩
  obtain ⟨d, b, hd, hdn, a, ha⟩ : ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
    obtain h | h | h : n % 4 = 2 ∨ n % 8 = 3 ∨ (n % 8 = 1 ∨ n % 8 = 5) := by omega
    · exact ThreeSquares.arith_even n h
    · exact ThreeSquares.arith_odd n ((n - 1) / 2) 1 hn (by omega) (by omega) (by omega)
    · exact ThreeSquares.arith_odd n ((3 * n - 1) / 2) 3 hn (by omega) (by omega) (by omega)
  have hpos : 0 < a := pos_of_mul_pos_right (by rw [← ha]; positivity) hdn.le
  obtain ⟨x, y, z, h⟩ := ThreeSquares.tern _ a b 1 (d * n - 1) 0 n 0 0 1 (Int.self_le_toNat a) hpos
    (by linarith) (by linear_combination -(n : ℤ) * ha)
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  zify
  simpa using h
