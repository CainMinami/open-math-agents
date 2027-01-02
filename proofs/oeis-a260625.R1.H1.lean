-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a260625_R1
import Mathlib

/-- Rounding division. -/
lemma rnd (a b : ℤ) (h : 0 < a) : ∃ k : ℤ, 4 * (b - k * a) ^ 2 ≤ a ^ 2 := by
  refine ⟨(2 * b + a) / (2 * a), ?_⟩
  have := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  simp only [Int.emod_def] at *
  nlinarith

/-- A positive binary form primitively represents a small `N`. -/
lemma bin (A B C D : ℤ) (h : 0 < A) (e : A * C - B ^ 2 = D) (i : 0 < D) :
    ∃ p q r s N : ℤ, p * s - q * r = 1 ∧ A * p ^ 2 + 2 * B * p * r + C * r ^ 2 = N ∧ 0 < N ∧
      3 * N ^ 2 ≤ 4 * D := by
  obtain ⟨k, _⟩ := rnd A B h
  generalize j : A * k ^ 2 - 2 * B * k + C = c
  have : A * c - (B - k * A) ^ 2 = D := by grind
  obtain l | l := le_or_gt A c
  · exact ⟨1, 0, 0, 1, A, rfl, by ring, h, by linarith [mul_le_mul_of_nonneg_left l h.le]⟩
  have : 0 < c := pos_of_mul_pos_right (by linarith [sq_nonneg (B - k * A)]) h.le
  obtain ⟨p, q, r, s, N, _, m, _, _⟩ := bin c (k * A - B) A D this (by grind) i
  exact ⟨r + k * p, s + k * q, -p, -q, N, by grind, by subst j; linear_combination m, ‹_›, ‹_›⟩
termination_by A.toNat
decreasing_by omega

/-- A positive ternary form of determinant one only takes sums of three squares. -/
lemma tern (a b c d e f x y z : ℤ) (h : 0 < a) (i : 0 < a * d - b ^ 2)
    (j : a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2 = 1) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  obtain ⟨p, q, r, s, N, o, k, _, _⟩ := bin _ (a * e - b * c) (a * f - c ^ 2) a i (by grind) h
  obtain rfl | _ : a = 1 ∨ 2 ≤ a := by omega
  · obtain rfl : N = 1 := by nlinarith
    exact ⟨x + b * y + c * z, (d * p + e * r) * y + (e * p + f * r) * z - (b * p + c * r) * (b * y + c * z),
      p * z - r * y, by
        linear_combination (d * y ^ 2 + 2 * e * y * z + f * z ^ 2 - (b * y + c * z) ^ 2) * k - (p * z - r * y) ^ 2 * j⟩
  obtain ⟨t, u⟩ := rnd a (b * p + c * r) h
  generalize v : b * p + c * r - t * a = g at u
  generalize w : d * p ^ 2 + 2 * e * p * r + f * r ^ 2 - 2 * t * (b * p + c * r) + t ^ 2 * a = m
  have l : m * a - g ^ 2 = N := by subst k v w; ring
  have : 0 < m := pos_of_mul_pos_left (by linarith [sq_nonneg g]) h.le
  have : m < a := by nlinarith [Int.le_self_sq N]
  obtain ⟨X, Y, Z, n⟩ := tern m g (d * p * q + e * (p * s + q * r) + f * r * s - t * (b * q + c * s)) a
    (b * q + c * s) (d * q ^ 2 + 2 * e * q * s + f * s ^ 2) (s * y - q * z) (x + t * (s * y - q * z))
    (p * z - r * y) ‹_› (by omega) (by subst v w; linear_combination (p * s - q * r) ^ 2 * j + (p * s - q * r + 1) * o)
  exact ⟨X, Y, Z, by
    subst v w
    linear_combination n + (2 * b * x * y + 2 * c * x * z + (p * s - q * r + 1) * (d * y ^ 2 + f * z ^ 2 + 2 * e * y * z)) * o⟩
termination_by a.toNat
decreasing_by omega

theorem OMA.solution : OMA.R_oeis_a260625_R1.H1 := by
  intro n _ _
  obtain ⟨c, m, r, ⟨h, _, l, i⟩, j⟩ : ∃ c m r : ℕ, ((c * n : ℤ) = m * r + 1 ∧
      (r % 4 = 1 ∧ c % 4 = 1 ∨ r % 2 = 1 ∧ c % 4 = 3) ∧ r < 4 * n ∧ m ∣ 2) ∧
      jacobiSym (-m) (c % (4 * m)) = 1 := by
    obtain k | k | k : n % 4 = 2 ∨ n % 8 = 3 ∨ n % 4 = 1 := by omega
    · exact ⟨1, 1, n - 1, by omega, by norm_num⟩
    · exact ⟨1, 2, n / 2, by omega, by norm_num⟩
    · exact ⟨3, 2, 3 * n / 2, by omega, by norm_num⟩
  obtain ⟨p, -, hp, k⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * n) (a := r) (by omega)
    (((Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))).pow_right 2).mul_right
      (Nat.isCoprime_iff_coprime.1 ⟨-m, c, by grind⟩))
  have : p % 4 = r % 4 := k.of_mul_right n
  obtain ⟨d, e, g⟩ : ∃ d : ℕ, (d * n : ℤ) = m * p + 1 ∧ d % (4 * m) = c % (4 * m) := by
    refine ⟨4 * m * (p / (4 * n)) + c, ?_, Nat.mul_add_mod _ _ _⟩
    have := Nat.div_add_mod p (4 * n)
    rw [Nat.mod_eq_of_modEq k l] at this
    zify at this ⊢
    grind
  have : d % 4 = c % 4 := Nat.ModEq.of_mul_right m g
  have : Fact p.Prime := ⟨hp⟩
  have o : Odd p := Nat.odd_iff.2 (by omega)
  have o' : Odd d := Nat.odd_iff.2 (by omega)
  have q : jacobiSym (-m * p) d = 1 :=
    (jacobiSym.mod_left' (Int.modEq_iff_dvd.2 ⟨n, by grind⟩)).trans (jacobiSym.one_left _)
  rw [jacobiSym.mul_left, jacobiSym.mod_right _ o', Int.natAbs_neg, Int.natAbs_natCast, g, j, one_mul] at q
  obtain ⟨b, s⟩ := ZMod.isSquare_of_jacobiSym_eq_one (p := p) (a := -d) (by
    rw [jacobiSym.neg _ o, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.1 o),
      jacobiSym.quadratic_reciprocity o' o, q, mul_one, ← pow_add]
    exact Even.neg_one_pow (by rw [Nat.even_add, Nat.even_mul, Nat.even_iff, Nat.even_iff]; omega))
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨a, t⟩ : (m * p : ℤ) ∣ (b + p * (b + d)) ^ 2 + d := by
    refine (mul_dvd_mul_right (Int.natCast_dvd_natCast.2 i) _).trans
      (IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 o)) ?_ ?_)
    · simp [← even_iff_two_dvd, parity_simps, Nat.not_even_iff_odd.2 o]
      tauto
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp at s ⊢
      grind
  have := o'.pos
  obtain ⟨u, v, w, h⟩ := tern a (b + p * (b + d)) 1 (m * p) 0 n 0 0 1
    (pos_of_mul_pos_right (by rw [← t]; positivity) (by positivity : (0:ℤ) ≤ m * p))
    (by grind) (by linear_combination (-n : ℤ) * t + e)
  exact ⟨u.natAbs, v.natAbs, w.natAbs, by zify; simp [h]⟩
