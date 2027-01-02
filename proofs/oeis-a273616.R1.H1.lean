-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a273616_R1
import Mathlib

namespace ThreeSquares

open Matrix
open scoped NumberTheorySymbols

/-! Positive definite unimodular forms of rank three are sums of three squares. -/

/-- Some unimodular change of variables minimises the leading coefficient. -/
lemma exists_min {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hM : M.PosDef) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, P.det = 1 ∧ (Pᵀ * M * P).PosDef ∧
      ∀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, Q.det = 1 →
        (Pᵀ * M * P) 0 0 ≤ (Qᵀ * (Pᵀ * M * P) * Q) 0 0 := by
  have pd : ∀ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, P.det = 1 → (Pᵀ * M * P).PosDef :=
    fun P h => by
      simpa using hM.conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det P).2 (by simp [h])))
  obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ := Int.exists_least_of_bdd
    (P := fun v => ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, P.det = 1 ∧ (Pᵀ * M * P) 0 0 = v)
    ⟨0, fun _ ⟨P, hP, h⟩ => h ▸ (pd P hP).diag_pos.le⟩ ⟨_, 1, det_one, rfl⟩
  exact ⟨P, hP, pd P hP, fun Q hQ => h _ ⟨P * Q, by simp [hP, hQ], by simp [Matrix.mul_assoc]⟩⟩

lemma round_exists (a b : ℤ) (ha : 0 < a) : ∃ k : ℤ, |2 * (b - k * a)| ≤ a :=
  ⟨(2 * b + a) / (2 * a), abs_le.2 (by
    have := Int.ediv_mul_le (2 * b + a) (show 2 * a ≠ 0 by omega)
    have := Int.lt_ediv_add_one_mul_self (2 * b + a) (show 0 < 2 * a by omega)
    constructor <;> linarith)⟩

/-- Reduction of binary forms. -/
lemma bred (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.PosDef) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ, R.det = 1 ∧ |2 * (Rᵀ * M * R) 0 1| ≤ (Rᵀ * M * R) 0 0 ∧
      3 * (Rᵀ * M * R) 0 0 ^ 2 ≤ 4 * M.det := by
  obtain ⟨P, hP, hN, h⟩ := exists_min M hM
  have e : ∀ S : Matrix (Fin 2) (Fin 2) ℤ, (P * S)ᵀ * M * (P * S) = Sᵀ * (Pᵀ * M * P) * S :=
    fun S => by simp [Matrix.mul_assoc]
  have hdN : (Pᵀ * M * P).det = M.det := by simp [hP]
  generalize Pᵀ * M * P = N at hN h e hdN
  have h10 : N 1 0 = N 0 1 := by simpa using hN.isHermitian.apply 0 1
  obtain ⟨k, hk⟩ := round_exists _ (N 0 1) (hN.diag_pos (i := 0))
  have h1 := h !![-k, -1; 1, 0] (by simp [det_fin_two])
  refine ⟨P * !![1, -k; 0, 1], by simp [hP, det_fin_two], ?_⟩
  rw [e, ← hdN, det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, -abs_mul] at h1 ⊢
  have h2 := abs_le.1 hk
  refine ⟨by convert hk using 3; ring, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (hN.diag_pos (i := 0)).le, sq_le_sq' h2.1 h2.2]

lemma tern (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : M.PosDef) (hd : M.det = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, M = Uᵀ * U := by
  obtain ⟨P, hP, hN, h⟩ := exists_min M hM
  have e : ∀ S : Matrix (Fin 3) (Fin 3) ℤ, (P * S)ᵀ * M * (P * S) = Sᵀ * (Pᵀ * M * P) * S :=
    fun S => by simp [Matrix.mul_assoc]
  have hdN : (Pᵀ * M * P).det = 1 := by simp [hP, hd]
  generalize Pᵀ * M * P = N at hN h e hdN
  have h10 : N 1 0 = N 0 1 := by simpa using hN.isHermitian.apply 0 1
  have h20 : N 2 0 = N 0 2 := by simpa using hN.isHermitian.apply 0 2
  have h21 : N 2 1 = N 1 2 := by simpa using hN.isHermitian.apply 1 2
  have ha : 0 < N 0 0 := hN.diag_pos
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin 3) (Fin 2) ℤ, B = !![-N 0 1, -N 0 2; N 0 0, 0; 0, N 0 0] :=
    ⟨_, rfl⟩
  have hBi : Function.Injective B.mulVec := fun x y h => by
    ext i
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [hB, mulVec, dotProduct, Fin.sum_univ_two, ha.ne'] at h1 h2
    fin_cases i <;> assumption
  have hT : (Bᴴ * N * B).det = N 0 0 ^ 3 := by
    rw [det_fin_three] at hdN
    simp [h10, h20, h21] at hdN
    simp [hB, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21]
    linear_combination N 0 0 ^ 3 * hdN
  obtain ⟨R, hR, h1, h2⟩ := bred _ (hN.conjTranspose_mul_mul_same hBi)
  have hX : (Rᵀ * (Bᴴ * N * B) * R).det = N 0 0 ^ 3 := by
    rw [det_mul, det_mul, det_transpose, hR, hT, one_mul, mul_one]
  rw [hT] at h2
  obtain ⟨k, hk⟩ := round_exists _ (N 0 1 * R 0 0 + N 0 2 * R 1 0) ha
  obtain ⟨l, hl⟩ := round_exists _ (N 0 1 * R 0 1 + N 0 2 * R 1 1) ha
  rw [det_fin_two] at hR hX
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 3) (Fin 3) ℤ,
      Q = !![1, -k, -l; 0, R 0 0, R 0 1; 0, R 1 0, R 1 1] := ⟨_, rfl⟩
  have hQd : Q.det = 1 := by
    simp [hQ, det_fin_three]
    linear_combination hR
  have hmin : N 0 0 ≤ (Qᵀ * N * Q) 1 1 := by
    convert h !![-k, -1, -l; R 0 0, 0, R 0 1; R 1 0, 0, R 1 1]
      (by simp [det_fin_three]; linear_combination hR) using 1
    simp [hQ, Matrix.mul_apply, Fin.sum_univ_three]
  have key : ∀ i j : Fin 2, (Rᵀ * (Bᴴ * N * B) * R) i j = N 0 0 * (N 0 0 * (Qᵀ * N * Q) i.succ j.succ -
      (Qᵀ * N * Q) 0 i.succ * (Qᵀ * N * Q) 0 j.succ) := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [hB, hQ, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, h10, h20, h21] <;> ring
  have q00 : (Qᵀ * N * Q) 0 0 = N 0 0 := by simp [hQ, Matrix.mul_apply, Fin.sum_univ_three]
  have q01 : (Qᵀ * N * Q) 0 1 = N 0 1 * R 0 0 + N 0 2 * R 1 0 - k * N 0 0 := by
    simp [hQ, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have q02 : (Qᵀ * N * Q) 0 2 = N 0 1 * R 0 1 + N 0 2 * R 1 1 - l * N 0 0 := by
    simp [hQ, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [← q01] at hk
  rw [← q02] at hl
  have s := (isHermitian_conjTranspose_mul_mul Q hN.isHermitian).apply
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial Q] at s
  have hPQ := e Q
  generalize Qᵀ * N * Q = L at hmin key q00 hk hl s hPQ
  have e00 := key 0 0
  have e01 := key 0 1
  have e11 := key 1 1
  have e10 := key 1 0
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e00 e01 e10 e11
  have a1 : N 0 0 = 1 := by
    by_contra hne
    have h3 : 8 ≤ N 0 0 ^ 3 := pow_le_pow_left₀ (by norm_num) (show 2 ≤ N 0 0 by omega) 3
    have h4 : 3 * N 0 0 ^ 3 ≤ 4 * (Rᵀ * (Bᴴ * N * B) * R) 0 0 := by
      have h5 := abs_le.1 hk
      rw [e00]
      linarith [mul_le_mul_of_nonneg_left hmin (mul_self_nonneg (N 0 0)),
        mul_le_mul_of_nonneg_left (sq_le_sq' h5.1 h5.2) ha.le]
    linarith [mul_self_le_mul_self (by positivity) h4, mul_le_mul_of_nonneg_right h3 (pow_pos ha 3).le]
  simp only [a1, one_mul, one_pow] at hk hl hmin h2 hX e00 e01 e10 e11 q00
  have z1 : L 0 1 = 0 := by rw [abs_le] at hk; omega
  have z2 : L 0 2 = 0 := by rw [abs_le] at hl; omega
  simp only [z1, z2, mul_zero, sub_zero] at e00 e01 e10 e11
  rw [e00] at h1 h2 hX
  rw [e01, e10, e11] at hX
  rw [e01] at h1
  have f11 : L 1 1 = 1 := by nlinarith
  rw [f11, abs_le] at h1
  have f12 : L 1 2 = 0 := by omega
  have f22 : L 2 2 = 1 := by simpa [f11, f12] using hX
  have hL : L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q00, z1, z2, f11, f12, f22, s 0 1, s 0 2, s 1 2]
  rw [hL] at hPQ
  refine ⟨(P * Q)⁻¹, ?_⟩
  have hu := mul_nonsing_inv (P * Q) (by simp [hP, hQd])
  have := congrArg (fun X => (P * Q)⁻¹ᵀ * X * (P * Q)⁻¹) hPQ
  simpa only [Matrix.mul_assoc, hu, Matrix.mul_one, ← Matrix.mul_assoc (P * Q)⁻¹ᵀ, ← transpose_mul,
    transpose_one, Matrix.one_mul] using this

/-! The arithmetic input: Dirichlet's theorem and quadratic reciprocity. -/

/-- Reciprocity gives a square root of `-d` modulo `p`. -/
lemma exists_sq (p d : ℕ) (hp : p.Prime) (hd : Odd d) (h : p % 4 = 1 ∨ p % 4 = 3 ∧ d % 4 = 3)
    (hj : J((p : ℤ) | d) = 1) : ∃ b : ℤ, (p : ℤ) ∣ b ^ 2 + d := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : J(-(d : ℤ) | p) = 1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.2 (by omega))]
    obtain h | ⟨h, h'⟩ := h
    · rw [ZMod.χ₄_nat_one_mod_four h, jacobiSym.quadratic_reciprocity_one_mod_four' hd h, hj, one_mul]
    · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four h' h, hj]
      rfl
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one h1
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨b, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
  push_cast at hx ⊢
  linear_combination -hx

/-- If `2 p = -1` mod `d` and `d` is `1` or `3` mod `8`, then `p` has Jacobi symbol one at `d`. -/
lemma jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) :
    J((p : ℤ) | d) = 1 := by
  have h : J(-2 * (p : ℤ) | d) = J(1 | d) := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 (by
    rw [neg_mul, sub_neg_eq_add, add_comm]
    exact_mod_cast hdvd))
  rwa [jacobiSym.mul_left, jacobiSym.at_neg_two (Nat.odd_iff.2 (by omega)), jacobiSym.one_left,
    ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega), if_pos hd8, one_mul] at h

lemma exists_prime (n r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * n) (hlt : r < 4 * n) :
    ∃ p j : ℕ, p.Prime ∧ p % 4 = r % 4 ∧ p = 4 * n * j + r := by
  have hc : r.Coprime (4 * n) :=
    (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd))).mul_right
      (Nat.Coprime.coprime_mul_left_right (k := b) (h ▸ by simp))
  obtain ⟨p, -, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * n) (by omega) hc
  refine ⟨p, p / (4 * n), hp, hm.of_mul_right n, ?_⟩
  rw [← Nat.mod_eq_of_lt hlt, ← show p % (4 * n) = r % (4 * n) from hm, Nat.div_add_mod]

/-- Lifting a root mod an odd `p` to a root mod `2 p`. -/
lemma lift_two (p d : ℕ) (hp : p % 2 = 1) (hd : d % 2 = 1) (b : ℤ) (h : (p : ℤ) ∣ b ^ 2 + d) :
    ∃ c : ℤ, (2 * p : ℤ) ∣ c ^ 2 + d := by
  refine ⟨b + p * (b + 1), IsCoprime.mul_dvd ⟨-(p / 2), 1, by omega⟩ ?_ ?_⟩
  · obtain ⟨k, rfl⟩ : Odd p := Nat.odd_iff.2 hp
    have h1 : Odd (b + (2 * k + 1 : ℕ) * (b + 1)) := ⟨b + k * b + k, by push_cast; ring⟩
    exact even_iff_two_dvd.1 (h1.pow.add_odd (by exact_mod_cast Nat.odd_iff.2 hd))
  · convert dvd_add h (dvd_mul_right (p : ℤ) (2 * b * (b + 1) + p * (b + 1) ^ 2)) using 1
    ring

theorem arith_main (n : ℕ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    ∃ d : ℕ, ∃ b : ℤ, 0 < d ∧ (d * n - 1 : ℤ) ∣ b ^ 2 + d := by
  by_cases h2 : n % 2 = 0
  · obtain ⟨p, j, hp, hp4, hpj⟩ := exists_prime n (n - 1) 1 1 (by omega) (by omega) (by omega)
    have hdN : (4 * j + 1) * n = p + 1 := by
      rw [hpj, add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      ring
    have hj : J((p : ℤ) | 4 * j + 1) = 1 := by
      rw [jacobiSym.mod_left' (a₂ := -1) (Int.modEq_iff_dvd.2 ⟨-n, by
        zify at hdN; push_cast; linear_combination hdN⟩),
        jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_one_mod_four (by omega)]
    obtain ⟨b, hb⟩ := exists_sq p (4 * j + 1) hp (Nat.odd_iff.2 (by omega)) (by omega) hj
    refine ⟨4 * j + 1, b, by omega, ?_⟩
    convert hb using 1
    zify at hdN
    push_cast
    linear_combination hdN
  · obtain ⟨c, r, hr, hc⟩ : ∃ c r, 2 * r + 1 = c * n ∧
        (c = 1 ∨ c = 3) ∧ (r % 4 = 1 ∨ r % 4 = 3 ∧ c = 3) ∧ r < 4 * n := by
      by_cases h : n % 8 = 3
      · exact ⟨1, n / 2, by omega, by omega⟩
      · exact ⟨3, 3 * n / 2, by omega, by omega⟩
    obtain ⟨p, j, hp, hp4, hpj⟩ := exists_prime n r 2 c (by omega) hr (by omega)
    have hdN : (8 * j + c) * n = 2 * p + 1 := by
      rw [hpj]
      linear_combination -hr
    obtain ⟨b0, hb0⟩ := exists_sq p (8 * j + c) hp (Nat.odd_iff.2 (by omega)) (by omega)
      (jacobi_p_d p _ (by omega) ⟨n, hdN.symm⟩)
    obtain ⟨b, hb⟩ := lift_two p (8 * j + c) (by omega) (by omega) b0 hb0
    refine ⟨8 * j + c, b, by omega, ?_⟩
    convert hb using 1
    zify at hdN
    push_cast
    linear_combination hdN

end ThreeSquares

open Matrix in
theorem OMA.solution : OMA.R_oeis_a273616_R1.H1 := by
  intro n h4 h8
  rcases lt_or_ge n 2 with hlt | hge
  · obtain rfl : n = 1 := by omega
    exact ⟨1, 0, 0, rfl⟩
  obtain ⟨d, b, hd, a, ha⟩ := ThreeSquares.arith_main n hge (by omega) h8
  have he : (0 : ℤ) < d * n - 1 := by
    have := Nat.mul_le_mul hd hge
    zify at this
    omega
  have ha0 : 0 < a := pos_of_mul_pos_right (ha ▸ by positivity) he.le
  have hM : (!![a, b, 1; b, d * n - 1, 0; 1, 0, (n : ℤ)]).PosDef := by
    refine .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x hx => ?_
    have key : 0 < d * (a * x 0 + b * x 1 + x 2) ^ 2 + (d * x 1 - b * x 2) ^ 2 + a * x 2 ^ 2 := by
      by_cases h2 : x 2 = 0
      · by_cases h1 : x 1 = 0
        · have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> assumption)
          simp [h1, h2]
          positivity
        · simp [h2]
          positivity
      · positivity
    refine pos_of_mul_pos_right (a := a * d) (key.trans_eq ?_) (by positivity)
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    linear_combination (d * x 1 ^ 2 + x 2 ^ 2) * ha
  obtain ⟨U, hU⟩ := ThreeSquares.tern _ hM (by
    simp [det_fin_three]
    linear_combination (-(n : ℤ)) * ha)
  refine ⟨(U 0 2).natAbs, (U 1 2).natAbs, (U 2 2).natAbs, ?_⟩
  have := congrFun (congrFun hU 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at this
  zify
  simp only [sq_abs]
  linear_combination this
