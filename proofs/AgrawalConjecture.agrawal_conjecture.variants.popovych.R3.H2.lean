import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R3

/-
Proof of H2 of AgrawalConjecture.agrawal_conjecture.variants.popovych.R3:
Quintic cyclotomic-norm Fermat pseudoprime theorems for BOTH `p = 5` and `p = 11` when `5 ∣ r`:
1. `(5 : ZMod n) ^ n = 5` from `(M5 - 1) ^ n = M5 ^ n - 1` (`det (M5 - 1) = 5` via LU
   factorization `L5 * (M5 - 1) = U5` and Galois conjugation `P5_2, P5_3`).
2. `(11 : ZMod n) ^ n = 11` from `(M5 + 2) ^ n = M5 ^ n + 2` (`det (M5 + 2) = 11` via
   `E5 * Q5 * (M5 + 2) = U5_2`, `det E5 = 1`, `det Q5 = 1`, `det U5_2 = 11`, and the same
   Galois conjugation `P5_2, P5_3`).
-/

open Polynomial

private lemma dvd_X_pow_sub_one_pop2 {R : Type*} [CommRing R] {d r : ℕ} (hd : d ∣ r) :
    (X ^ d - 1 : R[X]) ∣ X ^ r - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ d : R[X]) 1 k

private lemma pow_eq_pow_mod_pop2 {M : Type*} [Monoid M] {a : M} {d : ℕ}
    (hd : a ^ d = 1) (n : ℕ) : a ^ n = a ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hd, one_pow, one_mul]

private lemma det_eq_of_conj_inv_pop2 {m : ℕ} {R : Type*} [CommRing R]
    {A B P Q : Matrix (Fin m) (Fin m) R}
    (hPQ : P * Q = 1) (hconj : P * A = B * P) : A.det = B.det := by
  have h1 : P.det * A.det = B.det * P.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hconj]
  have h2 : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  calc A.det = (P.det * Q.det) * A.det := by rw [h2, one_mul]
    _ = Q.det * (P.det * A.det) := by ring
    _ = Q.det * (B.det * P.det) := by rw [h1]
    _ = B.det * (P.det * Q.det) := by ring
    _ = B.det := by rw [h2, mul_one]

private def M5p (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, -1;
     1, 0, 0, -1;
     0, 1, 0, -1;
     0, 0, 1, -1]

private def M5psq (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, -1, 1;
     0, 0, -1, 0;
     1, 0, -1, 0;
     0, 1, -1, 0]

private def L5p (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     1, 1, 1, 0;
     1, 1, 1, 1]

private def U5p (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![-1, 0, 0, -1;
     0, -1, 0, -2;
     0, 0, -1, -3;
     0, 0, 0, -5]

private def Q5p (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0]

private def E5p (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     2, -4, 8, 1]

private def U5p2 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 2, 0, -1;
     0, 1, 2, -1;
     0, 0, 1, 1;
     0, 0, 0, 11]

private def P5p_2 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, -1, 0;
     0, 0, -1, 1;
     0, 1, -1, 0;
     0, 0, -1, 0]

private def P5p_3 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, -1;
     0, 0, 1, -1;
     0, 0, 0, -1;
     0, 1, 0, -1]

private lemma M5p_sq (R : Type*) [CommRing R] : (M5p R) ^ 2 = M5psq R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M5p, M5psq, sq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma M5p_pow_five (R : Type*) [CommRing R] : (M5p R) ^ 5 = 1 := by
  have h4 : (M5p R) ^ 4 = M5psq R * M5psq R := by
    calc (M5p R) ^ 4 = (M5p R) ^ 2 * (M5p R) ^ 2 := by rw [← pow_add]
      _ = M5psq R * M5psq R := by rw [M5p_sq]
  have h4_eq : M5psq R * M5psq R =
      !![-1, 1, 0, 0;
         -1, 0, 1, 0;
         -1, 0, 0, 1;
         -1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M5psq, Matrix.mul_apply, Fin.sum_univ_four]
  have h5 : (M5p R) ^ 5 = (M5p R) ^ 4 * M5p R := by rw [pow_succ]
  rw [h5, h4, h4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M5p, Matrix.mul_apply, Fin.sum_univ_four]

private lemma L5p_mul_M5p_sub_one (R : Type*) [CommRing R] :
    L5p R * (M5p R - 1) = U5p R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L5p, M5p, U5p, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma det_M5p_sub_one (R : Type*) [CommRing R] : (M5p R - 1).det = 5 := by
  have hLt_tri : (L5p R).transpose.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L5p]
  have hU_tri : (U5p R).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U5p]
  have hdetL : (L5p R).det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_tri]
    simp [L5p, Fin.prod_univ_four]
  have hdetU : (U5p R).det = 5 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U5p, Fin.prod_univ_four]
  have h := congrArg Matrix.det (L5p_mul_M5p_sub_one R)
  rw [Matrix.det_mul, hdetL, one_mul, hdetU] at h
  exact h

private lemma det_Q5p (R : Type*) [CommRing R] : (Q5p R).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : Q5p R 0 0 = 0 := rfl
  have h1 : Q5p R 0 1 = 1 := rfl
  have h2 : Q5p R 0 2 = 0 := rfl
  have h3 : Q5p R 0 3 = 0 := rfl
  rw [h0, h1, h2, h3]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.val_one, pow_one, mul_one]
  rw [Matrix.det_fin_three]
  simp [Q5p, Fin.succAbove]

private lemma E5p_Q5p_mul_M5p_add_two (R : Type*) [CommRing R] :
    (E5p R * Q5p R) * (M5p R + 2) = U5p2 R := by
  have h2mat : (2 : Matrix (Fin 4) (Fin 4) R) = (2 : R) • 1 := by
    rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul, one_add_one_eq_two]
  have hEQ : E5p R * Q5p R =
      !![0, 1, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1;
         -1, 2, -4, 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E5p, Q5p, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hEQ, h2mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [M5p, U5p2, Matrix.mul_apply, Fin.sum_univ_four]; try ring)

private lemma det_M5p_add_two (R : Type*) [CommRing R] : (M5p R + 2).det = 11 := by
  have hEt_tri : (E5p R).transpose.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [E5p]
  have hU_tri : (U5p2 R).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U5p2]
  have hdetE : (E5p R).det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hEt_tri]
    simp [E5p, Fin.prod_univ_four]
  have hdetU : (U5p2 R).det = 11 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U5p2, Fin.prod_univ_four]
  have h := congrArg Matrix.det (E5p_Q5p_mul_M5p_add_two R)
  rw [Matrix.det_mul, Matrix.det_mul, hdetE, det_Q5p R, one_mul, one_mul, hdetU] at h
  exact h

private lemma P5p_2_mul_P5p_3 (R : Type*) [CommRing R] : P5p_2 R * P5p_3 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5p_2, P5p_3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma P5p_3_mul_P5p_2 (R : Type*) [CommRing R] : P5p_3 R * P5p_2 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5p_2, P5p_3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma P5p_2_conj_M5p (R : Type*) [CommRing R] :
    P5p_2 R * M5p R = (M5p R) ^ 2 * P5p_2 R := by
  rw [M5p_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5p_2, M5p, M5psq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma det_M5p_pow_add_scalar (R : Type*) [CommRing R] (c : R) {j : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) :
    ((M5p R) ^ j + c • (1 : Matrix (Fin 4) (Fin 4) R)).det =
      (M5p R + c • (1 : Matrix (Fin 4) (Fin 4) R)).det := by
  have hP23 := P5p_2_mul_P5p_3 R
  have hP32 := P5p_3_mul_P5p_2 R
  have hconjM2 := P5p_2_conj_M5p R
  have hM5 := M5p_pow_five R
  have hshift : ∀ (P Q : Matrix (Fin 4) (Fin 4) R) (k : ℕ),
      P * Q = 1 → P * M5p R = (M5p R) ^ k * P →
      ((M5p R) ^ k + c • (1 : Matrix (Fin 4) (Fin 4) R)).det =
        (M5p R + c • (1 : Matrix (Fin 4) (Fin 4) R)).det := by
    intro P Q k hPQ hconj
    have hconj' : P * (M5p R + c • 1) = ((M5p R) ^ k + c • 1) * P := by
      rw [mul_add, add_mul, hconj, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    exact (det_eq_of_conj_inv_pop2 hPQ hconj').symm
  rcases hj with rfl | rfl | rfl | rfl
  · rw [pow_one]
  · exact hshift (P5p_2 R) (P5p_3 R) 2 hP23 hconjM2
  · have hconjM2_3 : P5p_2 R * (M5p R) ^ 3 = M5p R * P5p_2 R := by
      have hM6 : (M5p R) ^ 6 = M5p R := by
        rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, hM5, one_mul, pow_one]
      calc P5p_2 R * (M5p R) ^ 3 = (P5p_2 R * M5p R) * M5p R * M5p R := by
            simp [pow_succ, Matrix.mul_assoc]
        _ = ((M5p R) ^ 2 * P5p_2 R) * M5p R * M5p R := by rw [hconjM2]
        _ = (M5p R) ^ 2 * (P5p_2 R * M5p R) * M5p R := by simp [Matrix.mul_assoc]
        _ = (M5p R) ^ 2 * ((M5p R) ^ 2 * P5p_2 R) * M5p R := by rw [hconjM2]
        _ = (M5p R) ^ 2 * (M5p R) ^ 2 * (P5p_2 R * M5p R) := by simp [Matrix.mul_assoc]
        _ = (M5p R) ^ 2 * (M5p R) ^ 2 * ((M5p R) ^ 2 * P5p_2 R) := by rw [hconjM2]
        _ = (M5p R) ^ 6 * P5p_2 R := by
          have h6 : (M5p R) ^ 2 * (M5p R) ^ 2 * (M5p R) ^ 2 = (M5p R) ^ 6 := by
            rw [← pow_add, ← pow_add]
          simp only [Matrix.mul_assoc, ← h6]
        _ = M5p R * P5p_2 R := by rw [hM6]
    have hconjM3 : P5p_3 R * M5p R = (M5p R) ^ 3 * P5p_3 R := by
      calc P5p_3 R * M5p R = P5p_3 R * (M5p R * 1) := by rw [mul_one]
        _ = P5p_3 R * (M5p R * (P5p_2 R * P5p_3 R)) := by rw [hP23]
        _ = P5p_3 R * ((M5p R * P5p_2 R) * P5p_3 R) := by simp [Matrix.mul_assoc]
        _ = P5p_3 R * ((P5p_2 R * (M5p R) ^ 3) * P5p_3 R) := by rw [hconjM2_3]
        _ = (P5p_3 R * P5p_2 R) * (M5p R) ^ 3 * P5p_3 R := by simp [Matrix.mul_assoc]
        _ = (M5p R) ^ 3 * P5p_3 R := by rw [hP32, one_mul]
    exact hshift (P5p_3 R) (P5p_2 R) 3 hP32 hconjM3
  · have hconjM4 : (P5p_2 R * P5p_2 R) * M5p R = (M5p R) ^ 4 * (P5p_2 R * P5p_2 R) := by
      calc (P5p_2 R * P5p_2 R) * M5p R = P5p_2 R * (P5p_2 R * M5p R) := by rw [Matrix.mul_assoc]
        _ = P5p_2 R * ((M5p R) ^ 2 * P5p_2 R) := by rw [hconjM2]
        _ = (P5p_2 R * M5p R) * M5p R * P5p_2 R := by simp [sq, Matrix.mul_assoc]
        _ = ((M5p R) ^ 2 * P5p_2 R) * M5p R * P5p_2 R := by rw [hconjM2]
        _ = (M5p R) ^ 2 * (P5p_2 R * M5p R) * P5p_2 R := by simp [Matrix.mul_assoc]
        _ = (M5p R) ^ 2 * ((M5p R) ^ 2 * P5p_2 R) * P5p_2 R := by rw [hconjM2]
        _ = (M5p R) ^ 4 * (P5p_2 R * P5p_2 R) := by
          have h4 : (M5p R) ^ 2 * (M5p R) ^ 2 = (M5p R) ^ 4 := by rw [← pow_add]
          simp only [Matrix.mul_assoc, ← h4]
    have hP4inv : (P5p_2 R * P5p_2 R) * (P5p_3 R * P5p_3 R) = 1 := by
      calc (P5p_2 R * P5p_2 R) * (P5p_3 R * P5p_3 R) =
            P5p_2 R * (P5p_2 R * P5p_3 R) * P5p_3 R := by simp [Matrix.mul_assoc]
        _ = P5p_2 R * 1 * P5p_3 R := by rw [hP23]
        _ = 1 := by rw [mul_one, hP23]
    exact hshift (P5p_2 R * P5p_2 R) (P5p_3 R * P5p_3 R) 4 hP4inv hconjM4

theorem OMA.solution :
    OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R3.H2 := by
  intro n r _ _ _ hg hdiv1 hdiv2 hcond
  exfalso
  rcases hcond with ⟨h5r, h5ne⟩ | ⟨h5r, h11ne⟩
  · -- Prime p = 5 from (X - 1)^n - (X^n - 1) at M5p
    have hnot5 : ¬ 5 ∣ n := by
      intro h5n
      have hd : 5 ∣ n.gcd r := Nat.dvd_gcd h5n h5r
      rw [hg] at hd
      omega
    have hX5 : (X ^ 5 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_pop2 h5r
    obtain ⟨q, hq⟩ := dvd_trans hX5 hdiv1
    have hev := congrArg (Polynomial.aeval (M5p (ZMod n))) hq
    simp only [map_sub, map_pow, map_one, map_mul, aeval_X] at hev
    rw [M5p_pow_five, sub_self, zero_mul, sub_eq_zero] at hev
    have hdet := congrArg Matrix.det hev
    rw [Matrix.det_pow, pow_eq_pow_mod_pop2 (M5p_pow_five (ZMod n)) n] at hdet
    have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    have hsub_eq : ∀ A : Matrix (Fin 4) (Fin 4) (ZMod n),
        A - 1 = A + (-1 : ZMod n) • (1 : Matrix (Fin 4) (Fin 4) (ZMod n)) := by
      intro A; simp [sub_eq_add_neg]
    rw [hsub_eq ((M5p (ZMod n)) ^ (n % 5)),
      det_M5p_pow_add_scalar (ZMod n) (-1 : ZMod n) hmod,
      ← hsub_eq (M5p (ZMod n)), det_M5p_sub_one (ZMod n)] at hdet
    exact h5ne hdet
  · -- Prime p = 11 from Popovych's (X + 2)^n - (X^n + 2) at M5p
    have hnot5 : ¬ 5 ∣ n := by
      intro h5n
      have hd : 5 ∣ n.gcd r := Nat.dvd_gcd h5n h5r
      rw [hg] at hd
      omega
    have hX5 : (X ^ 5 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_pop2 h5r
    obtain ⟨q, hq⟩ := dvd_trans hX5 hdiv2
    have hev := congrArg (Polynomial.aeval (M5p (ZMod n))) hq
    simp only [map_sub, map_pow, map_add, map_one, map_ofNat, map_mul, aeval_X] at hev
    rw [M5p_pow_five, sub_self, zero_mul, sub_eq_zero] at hev
    have hdet := congrArg Matrix.det hev
    rw [Matrix.det_pow, pow_eq_pow_mod_pop2 (M5p_pow_five (ZMod n)) n] at hdet
    have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    have hadd_eq : ∀ A : Matrix (Fin 4) (Fin 4) (ZMod n),
        A + 2 = A + (2 : ZMod n) • (1 : Matrix (Fin 4) (Fin 4) (ZMod n)) := by
      intro A
      congr 1
      rw [show (2 : ZMod n) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul,
        one_add_one_eq_two]
    rw [hadd_eq ((M5p (ZMod n)) ^ (n % 5)),
      det_M5p_pow_add_scalar (ZMod n) (2 : ZMod n) hmod,
      ← hadd_eq (M5p (ZMod n)), det_M5p_add_two (ZMod n)] at hdet
    exact h11ne hdet
