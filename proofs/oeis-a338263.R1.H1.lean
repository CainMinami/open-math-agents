-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a338263_R1
import Mathlib

namespace ThreeSquares

open Matrix
open scoped NumberTheorySymbols

theorem round_exists (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a := by
  have h1 := Int.emod_nonneg (2 * b + a) (show 2 * a ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (show 0 < 2 * a by omega)
  have h3 := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
  refine ⟨(2 * b + a) / (2 * a), ?_, ?_⟩ <;> nlinarith

/-- A positive definite binary form takes a small value on some primitive vector. -/
theorem bred (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 0 < A * p ^ 2 + 2 * B * p * r + C * r ^ 2 ∧
      3 * (A * p ^ 2 + 2 * B * p * r + C * r ^ 2) ^ 2 ≤ 4 * (A * C - B ^ 2) := by
  induction h : A.toNat using Nat.strong_induction_on generalizing A B C with
  | _ n ih =>
    obtain ⟨k, hk1, hk2⟩ := round_exists A B hA
    have e : (A * k ^ 2 - 2 * B * k + C) * A - (-(B - k * A)) ^ 2 = A * C - B ^ 2 := by ring
    by_cases hc : A ≤ A * k ^ 2 - 2 * B * k + C
    · refine ⟨1, 0, 0, 1, by ring, by simpa using hA, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hc hA.le]
    · have hC : 0 < A * k ^ 2 - 2 * B * k + C :=
        pos_of_mul_pos_left (by nlinarith [sq_nonneg (B - k * A)]) hA.le
      obtain ⟨p, q, r, s, hd, h2, h3⟩ := ih _ (by omega) _ (-(B - k * A)) A hC (by rwa [e]) rfl
      refine ⟨-k * p - r, -k * q - s, p, q, by linear_combination hd, ?_⟩
      rw [e] at h3
      exact ⟨by linarith, by linarith⟩

/-- A positive definite integer ternary form of determinant one is a sum of three squares. -/
theorem tern (A : Matrix (Fin 3) (Fin 3) ℤ) (hs : Aᵀ = A) (ha : 0 < A 0 0)
    (hm : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) (h1 : A.det = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, Uᵀ * U = A := by
  induction h : (A 0 0).toNat using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have e (i j) : A j i = A i j := congrFun (congrFun hs i) j
    have hD : (A 0 0 * A 1 1 - A 0 1 ^ 2) * (A 0 0 * A 2 2 - A 0 2 ^ 2) -
        (A 0 0 * A 1 2 - A 0 1 * A 0 2) ^ 2 = A 0 0 := by
      have := det_fin_three A
      rw [h1, e 0 1, e 0 2, e 1 2] at this
      linear_combination -(A 0 0) * this
    obtain ⟨p, q, r, s, hd, hS, h3⟩ := bred _ (A 0 0 * A 1 2 - A 0 1 * A 0 2)
      (A 0 0 * A 2 2 - A 0 2 ^ 2) hm (by rwa [hD])
    rw [hD] at h3
    obtain ⟨t, ht1, ht2⟩ := round_exists (A 0 0) (-(A 0 1 * p + A 0 2 * r)) ha
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M = !![t, -1, 0; p, 0, q; r, 0, s] := ⟨_, rfl⟩
    have hM1 : M.det = 1 := by
      simp [hM, det_fin_three]
      linear_combination hd
    obtain ⟨B, hB⟩ : ∃ B, B = Mᵀ * A * M := ⟨_, rfl⟩
    have hBs : Bᵀ = B := by simp [hB, hs, Matrix.mul_assoc]
    have hB1 : B.det = 1 := by simp [hB, hM1, h1]
    have h11 : B 1 1 = A 0 0 := by simp [hB, hM, mul_apply, Fin.sum_univ_three]
    have h01 : B 0 1 = -(A 0 1 * p + A 0 2 * r) - t * A 0 0 := by
      simp [hB, hM, mul_apply, Fin.sum_univ_three, e 0 1, e 0 2]
      ring
    have h00 : (A 0 0 * A 1 1 - A 0 1 ^ 2) * p ^ 2 + 2 * (A 0 0 * A 1 2 - A 0 1 * A 0 2) * p * r +
        (A 0 0 * A 2 2 - A 0 2 ^ 2) * r ^ 2 = A 0 0 * B 0 0 - B 0 1 ^ 2 := by
      rw [h01]
      simp [hB, hM, mul_apply, Fin.sum_univ_three, e 0 1, e 0 2, e 1 2]
      ring
    rw [h00] at hS h3
    rw [← h01] at ht1 ht2
    have h00pos : 0 < B 0 0 := pos_of_mul_pos_right (by nlinarith [sq_nonneg (B 0 1)]) ha.le
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 3) (Fin 3) ℤ, Uᵀ * U = B := by
      rcases eq_or_lt_of_le (show 1 ≤ A 0 0 from ha) with h1a | h2a
      · have h0 : B 0 1 = 0 := by omega
        have hb : B 0 0 = 1 := by
          rw [← h1a, h0] at hS h3
          nlinarith
        have e' (i j) : B j i = B i j := congrFun (congrFun hBs i) j
        have := det_fin_three B
        rw [hB1, e' 0 1, e' 0 2, e' 1 2, hb, h0, h11, ← h1a] at this
        refine ⟨!![1, 0, B 0 2; 0, 1, B 1 2; 0, 0, 1], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_apply, Fin.sum_univ_three, e' 0 1, e' 0 2, e' 1 2, h0, hb, h11, ← h1a]
        linear_combination this
      · have hSa : A 0 0 * B 0 0 - B 0 1 ^ 2 < A 0 0 := by
          nlinarith [sq_nonneg (A 0 0 * B 0 0 - B 0 1 ^ 2 - 2)]
        have : B 0 0 < A 0 0 := by
          by_contra hh
          nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hh) ha.le]
        exact ih _ (by omega) B hBs h00pos (by rw [h11]; linarith) hB1 rfl
    refine ⟨U * M.adjugate, ?_⟩
    calc _ = M.adjugateᵀ * (Uᵀ * U) * M.adjugate := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (M * M.adjugate)ᵀ * A * (M * M.adjugate) := by
        simp only [hU, hB, transpose_mul, Matrix.mul_assoc]
      _ = A := by simp [mul_adjugate, hM1]

lemma exists_sq_of_jacobi (p d : ℕ) (hp : p.Prime) (h : J(-(d : ℤ) | p) = 1) :
    ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨x.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination -hx

lemma jacobi_pred (a d : ℕ) (h : d ∣ a + 1) : J((a : ℤ) | d) = J(-1 | d) :=
  jacobiSym.mod_left' (Int.modEq_iff_dvd.2
    ((dvd_neg.2 (Int.natCast_dvd_natCast.2 h)).trans (dvd_of_eq (by push_cast; ring))))

lemma jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) :
    J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  rw [← neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd, ZMod.χ₄_nat_one_mod_four hp4,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpodd, jacobi_pred p d hdvd,
    jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_one_mod_four hd4]
  rfl

lemma jacobi_case_two (p d : ℕ)
    (hres : (p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3)) ∨ (p % 4 = 3 ∧ d % 8 = 3))
    (hdvd : d ∣ 2 * p + 1) : J(-(d : ℤ) | p) = 1 := by
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  have hdodd : Odd d := Nat.odd_iff.2 (by omega)
  have hpd : J((p : ℤ) | d) = 1 := by
    have h3 := jacobi_pred (2 * p) d hdvd
    push_cast at h3
    rw [jacobiSym.mul_left, jacobiSym.at_two hdodd, jacobiSym.at_neg_one hdodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h3
    rcases (show d % 8 = 1 ∨ d % 8 = 3 by omega) with h | h <;>
      simpa [h, show d % 2 = 1 by omega, show d % 4 = d % 8 % 4 by omega] using h3
  rw [← neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd]
  rcases hres with ⟨hp4, -⟩ | ⟨hp4, hd8⟩
  · rw [ZMod.χ₄_nat_one_mod_four hp4,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd, hpd]
    rfl
  · have hd4 : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 hp4, hpd]
    rfl

lemma exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N))
    (hlt : r < 4 * N) : ∃ p j : ℕ, p.Prime ∧ p = 4 * N * j + r := by
  obtain ⟨p, -, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * N) (a := r) (by omega) hr
  exact ⟨p, p / (4 * N), hp, by rw [← Eq.trans hmod (Nat.mod_eq_of_lt hlt), Nat.div_add_mod]⟩

lemma coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) :
    r.Coprime (4 * N) := by
  have : (a * r).Coprime (b * N) := by simp [← h]
  exact Nat.Coprime.mul_right
    (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd)))
    this.coprime_mul_left.coprime_mul_left_right

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b : ℤ)
    (h : (p : ℤ) ∣ b ^ 2 + d) : ∃ b : ℤ, (2 * p : ℤ) ∣ b ^ 2 + d := by
  have hcop : IsCoprime (2 : ℤ) p :=
    mod_cast Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hp2))
  refine ⟨b + p * (b + 1), hcop.mul_dvd (even_iff_two_dvd.1 ?_) ?_⟩
  · simp [Int.even_add, Int.even_mul, Int.even_pow, ← Int.not_even_iff_odd, Nat.even_iff, hp2, hd]
  · have e : (b + p * (b + 1)) ^ 2 + (d : ℤ) =
        b ^ 2 + d + p * ((b + 1) * (2 * b + p * (b + 1))) := by ring
    rw [e]
    exact dvd_add h (dvd_mul_right _ _)

lemma arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
    (hres : (r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3)) ∨ (r % 4 = 3 ∧ c % 8 = 3))
    (hlt : r < 4 * N) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression N r (by omega)
    (coprime_four_mul N r 2 c (by omega) hrel) hlt
  have hp4 : p % 4 = r % 4 := by rw [hpeq, mul_assoc, Nat.mul_add_mod]
  obtain ⟨d, hd⟩ : ∃ d, d = 8 * j + c := ⟨_, rfl⟩
  have hdN : d * N = 2 * p + 1 := by rw [hd, hpeq]; linear_combination -hrel
  have hd8 : d % 8 = c % 8 := by rw [hd, Nat.mul_add_mod]
  obtain ⟨b0, hb0⟩ := exists_sq_of_jacobi p d hp (jacobi_case_two p d (by omega) ⟨N, hdN.symm⟩)
  obtain ⟨b, hb⟩ := lift_two p d (by omega) (by omega) b0 hb0
  have e : (d : ℤ) * N - 1 = 2 * p := by
    have : (d : ℤ) * N = 2 * p + 1 := mod_cast hdN
    omega
  have := hp.pos
  exact ⟨d, b, by omega, by omega, by rwa [e]⟩

lemma arith_even (N : ℕ) (hN : N % 4 = 2) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * N - 1 ∧ (d * N - 1) ∣ b ^ 2 + d := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  obtain ⟨p, j, hp, hpeq⟩ := exists_prime_in_progression (r + 1) r (by omega)
    (coprime_four_mul (r + 1) r 1 1 (by omega) (by ring)) (by omega)
  have hp4 : p % 4 = 1 := by rw [hpeq, mul_assoc, Nat.mul_add_mod]; omega
  obtain ⟨d, hd⟩ : ∃ d, d = 4 * j + 1 := ⟨_, rfl⟩
  have hdN : d * (r + 1) = p + 1 := by rw [hd, hpeq]; ring
  obtain ⟨b, hb⟩ := exists_sq_of_jacobi p d hp
    (jacobi_case_one p d hp4 (by omega) ⟨r + 1, hdN.symm⟩)
  have e : (d : ℤ) * (r + 1 : ℕ) - 1 = p := by
    have : (d : ℤ) * (r + 1 : ℕ) = p + 1 := mod_cast hdN
    omega
  have := hp.pos
  exact ⟨d, b, by omega, by omega, by rwa [e]⟩

theorem arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d b : ℤ, 0 < d ∧ 0 < d * n - 1 ∧ (d * n - 1) ∣ b ^ 2 + d := by
  lift n to ℕ using by omega
  rcases (show n % 4 = 2 ∨ n % 4 = 1 ∨ n % 8 = 3 by omega) with h | h | h
  · exact arith_even n h
  · exact arith_odd n ((3 * n - 1) / 2) 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact arith_odd n ((n - 1) / 2) 1 (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A nonnegative integer that is not divisible by 4 and not 7 mod 8 is a sum of three squares. -/
theorem sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases lt_or_ge n 2 with hlt | hge
  · exact ⟨1, 0, 0, by norm_num; omega⟩
  obtain ⟨d, b, hd, hdn, a, ha⟩ := arith_main n hge h4 h8
  have hpos : 0 < a := pos_of_mul_pos_right (ha ▸ by positivity) hdn.le
  obtain ⟨U, hU⟩ := tern !![a, b, 1; b, d * n - 1, 0; 1, 0, n]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) hpos
    (show 0 < a * (d * n - 1) - b ^ 2 by linarith)
    (by simp [det_fin_three]; linear_combination (-n) * ha)
  refine ⟨U 0 2, U 1 2, U 2 2, ?_⟩
  have := congrFun (congrFun hU 2) 2
  simpa [mul_apply, Fin.sum_univ_three, sq] using this

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a338263_R1.H1 := by
  intro n h4 h8
  obtain ⟨x, y, z, h⟩ := ThreeSquares.sum_three_sq_of_good n (by positivity) (by omega) (by omega)
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  zify
  simpa only [sq_abs] using h.symm
