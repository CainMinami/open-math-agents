import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R3

/-
Proof of H2 of AgrawalConjecture.agrawal_conjecture.R3:
Cyclotomic-norm Fermat pseudoprime theorems for primes 3 and 5:
1. If `3 ∣ r`, evaluating `(X ^ 3 - 1) ∣ (X - 1) ^ n - (X ^ n - 1)` at the `2 × 2` companion
   matrix `M₃ = !![0, -1; 1, -1]` of `Φ₃(X)` (`M₃ ^ 3 = 1`) and taking determinants yields
   `(3 : ZMod n) ^ n = 3`.
2. If `5 ∣ r`, evaluating `(X ^ 5 - 1) ∣ (X - 1) ^ n - (X ^ n - 1)` at the `4 × 4` companion
   matrix `M₅` of `Φ₅(X)` (`M₅ ^ 5 = 1`), computing `det (M₅ - 1) = 5` via LU-triangularization
   `L * (M₅ - 1) = U`, and proving `det (M₅ ^ j - 1) = det (M₅ - 1)` for `j ∈ {1, 2, 3, 4}` via
   explicit Galois conjugation matrices `P₂, P₃` (`P₂ * P₃ = 1`, `P₂ * M₅ = M₅^2 * P₂`) yields
   `(5 : ZMod n) ^ n = 5`.
-/

open Polynomial

private lemma dvd_X_pow_sub_one_of_dvd_h2 {R : Type*} [CommRing R] {d r : ℕ} (hd : d ∣ r) :
    (X ^ d - 1 : R[X]) ∣ X ^ r - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ d : R[X]) 1 k

private lemma pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {a : M} {d : ℕ}
    (hd : a ^ d = 1) (n : ℕ) : a ^ n = a ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hd, one_pow, one_mul]

private lemma det_eq_of_conj_inv {m : ℕ} {R : Type*} [CommRing R]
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

private def M5 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, -1;
     1, 0, 0, -1;
     0, 1, 0, -1;
     0, 0, 1, -1]

private def M5sq (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, -1, 1;
     0, 0, -1, 0;
     1, 0, -1, 0;
     0, 1, -1, 0]

private def L5 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     1, 1, 1, 0;
     1, 1, 1, 1]

private def U5 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![-1, 0, 0, -1;
     0, -1, 0, -2;
     0, 0, -1, -3;
     0, 0, 0, -5]

private def P5_2 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, -1, 0;
     0, 0, -1, 1;
     0, 1, -1, 0;
     0, 0, -1, 0]

private def P5_3 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, -1;
     0, 0, 1, -1;
     0, 0, 0, -1;
     0, 1, 0, -1]

private lemma M5_sq (R : Type*) [CommRing R] : (M5 R) ^ 2 = M5sq R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M5, M5sq, sq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma M5_pow_five (R : Type*) [CommRing R] : (M5 R) ^ 5 = 1 := by
  have h4 : (M5 R) ^ 4 = M5sq R * M5sq R := by
    calc (M5 R) ^ 4 = (M5 R) ^ 2 * (M5 R) ^ 2 := by rw [← pow_add]
      _ = M5sq R * M5sq R := by rw [M5_sq]
  have h4_eq : M5sq R * M5sq R =
      !![-1, 1, 0, 0;
         -1, 0, 1, 0;
         -1, 0, 0, 1;
         -1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M5sq, Matrix.mul_apply, Fin.sum_univ_four]
  have h5 : (M5 R) ^ 5 = (M5 R) ^ 4 * M5 R := by rw [pow_succ]
  rw [h5, h4, h4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M5, Matrix.mul_apply, Fin.sum_univ_four]

private lemma L5_mul_M5_sub_one (R : Type*) [CommRing R] :
    L5 R * (M5 R - 1) = U5 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L5, M5, U5, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma det_M5_sub_one (R : Type*) [CommRing R] : (M5 R - 1).det = 5 := by
  have hLt_tri : (L5 R).transpose.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L5]
  have hU_tri : (U5 R).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [U5]
  have hdetL : (L5 R).det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_tri]
    simp [L5, Fin.prod_univ_four]
  have hdetU : (U5 R).det = 5 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U5, Fin.prod_univ_four]
  have h := congrArg Matrix.det (L5_mul_M5_sub_one R)
  rw [Matrix.det_mul, hdetL, one_mul, hdetU] at h
  exact h

private lemma P5_2_mul_P5_3 (R : Type*) [CommRing R] : P5_2 R * P5_3 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5_2, P5_3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma P5_3_mul_P5_2 (R : Type*) [CommRing R] : P5_3 R * P5_2 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5_2, P5_3, Matrix.mul_apply, Fin.sum_univ_four]

private lemma P5_2_conj_M5 (R : Type*) [CommRing R] : P5_2 R * M5 R = (M5 R) ^ 2 * P5_2 R := by
  rw [M5_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P5_2, M5, M5sq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma det_M5_pow_sub_one (R : Type*) [CommRing R] {j : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) : ((M5 R) ^ j - 1).det = 5 := by
  have hdet1 := det_M5_sub_one R
  have hP23 := P5_2_mul_P5_3 R
  have hP32 := P5_3_mul_P5_2 R
  have hconjM2 := P5_2_conj_M5 R
  have hM5 := M5_pow_five R
  rcases hj with rfl | rfl | rfl | rfl
  · rw [pow_one]; exact hdet1
  · have hconj2 : P5_2 R * (M5 R - 1) = ((M5 R) ^ 2 - 1) * P5_2 R := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hconjM2]
    exact (det_eq_of_conj_inv hP23 hconj2).symm.trans hdet1
  · have hconjM2_3 : P5_2 R * (M5 R) ^ 3 = M5 R * P5_2 R := by
      have hM6 : (M5 R) ^ 6 = M5 R := by
        rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, hM5, one_mul, pow_one]
      calc P5_2 R * (M5 R) ^ 3 = (P5_2 R * M5 R) * M5 R * M5 R := by
            simp [pow_succ, Matrix.mul_assoc]
        _ = ((M5 R) ^ 2 * P5_2 R) * M5 R * M5 R := by rw [hconjM2]
        _ = (M5 R) ^ 2 * (P5_2 R * M5 R) * M5 R := by simp [Matrix.mul_assoc]
        _ = (M5 R) ^ 2 * ((M5 R) ^ 2 * P5_2 R) * M5 R := by rw [hconjM2]
        _ = (M5 R) ^ 2 * (M5 R) ^ 2 * (P5_2 R * M5 R) := by simp [Matrix.mul_assoc]
        _ = (M5 R) ^ 2 * (M5 R) ^ 2 * ((M5 R) ^ 2 * P5_2 R) := by rw [hconjM2]
        _ = (M5 R) ^ 6 * P5_2 R := by
          have h6 : (M5 R) ^ 2 * (M5 R) ^ 2 * (M5 R) ^ 2 = (M5 R) ^ 6 := by
            rw [← pow_add, ← pow_add]
          simp only [Matrix.mul_assoc, ← h6]
        _ = M5 R * P5_2 R := by rw [hM6]
    have hconjM3 : P5_3 R * M5 R = (M5 R) ^ 3 * P5_3 R := by
      calc P5_3 R * M5 R = P5_3 R * (M5 R * 1) := by rw [mul_one]
        _ = P5_3 R * (M5 R * (P5_2 R * P5_3 R)) := by rw [hP23]
        _ = P5_3 R * ((M5 R * P5_2 R) * P5_3 R) := by simp [Matrix.mul_assoc]
        _ = P5_3 R * ((P5_2 R * (M5 R) ^ 3) * P5_3 R) := by rw [hconjM2_3]
        _ = (P5_3 R * P5_2 R) * (M5 R) ^ 3 * P5_3 R := by simp [Matrix.mul_assoc]
        _ = (M5 R) ^ 3 * P5_3 R := by rw [hP32, one_mul]
    have hconj3 : P5_3 R * (M5 R - 1) = ((M5 R) ^ 3 - 1) * P5_3 R := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hconjM3]
    exact (det_eq_of_conj_inv hP32 hconj3).symm.trans hdet1
  · have hconjM4 : (P5_2 R * P5_2 R) * M5 R = (M5 R) ^ 4 * (P5_2 R * P5_2 R) := by
      calc (P5_2 R * P5_2 R) * M5 R = P5_2 R * (P5_2 R * M5 R) := by rw [Matrix.mul_assoc]
        _ = P5_2 R * ((M5 R) ^ 2 * P5_2 R) := by rw [hconjM2]
        _ = (P5_2 R * M5 R) * M5 R * P5_2 R := by simp [sq, Matrix.mul_assoc]
        _ = ((M5 R) ^ 2 * P5_2 R) * M5 R * P5_2 R := by rw [hconjM2]
        _ = (M5 R) ^ 2 * (P5_2 R * M5 R) * P5_2 R := by simp [Matrix.mul_assoc]
        _ = (M5 R) ^ 2 * ((M5 R) ^ 2 * P5_2 R) * P5_2 R := by rw [hconjM2]
        _ = (M5 R) ^ 4 * (P5_2 R * P5_2 R) := by
          have h4 : (M5 R) ^ 2 * (M5 R) ^ 2 = (M5 R) ^ 4 := by rw [← pow_add]
          simp only [Matrix.mul_assoc, ← h4]
    have hP4inv : (P5_2 R * P5_2 R) * (P5_3 R * P5_3 R) = 1 := by
      calc (P5_2 R * P5_2 R) * (P5_3 R * P5_3 R) = P5_2 R * (P5_2 R * P5_3 R) * P5_3 R := by
            simp [Matrix.mul_assoc]
        _ = P5_2 R * 1 * P5_3 R := by rw [hP23]
        _ = 1 := by rw [mul_one, hP23]
    have hconj4 : (P5_2 R * P5_2 R) * (M5 R - 1) = ((M5 R) ^ 4 - 1) * (P5_2 R * P5_2 R) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hconjM4]
    exact (det_eq_of_conj_inv hP4inv hconj4).symm.trans hdet1

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R3.H2 := by
  intro n r _ _ _ hg hdiv hcond
  exfalso
  rcases hcond with ⟨h3r, h3ne⟩ | ⟨h5r, h5ne⟩
  · -- Prime p = 3 via 2x2 companion matrix M3 of Phi_3
    have hnot3 : ¬ 3 ∣ n := by
      intro h3n
      have hd : 3 ∣ n.gcd r := Nat.dvd_gcd h3n h3r
      rw [hg] at hd
      omega
    let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![0, -1; 1, -1]
    have hM3 : M ^ 3 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have hX3 : (X ^ 3 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_of_dvd_h2 h3r
    obtain ⟨q, hq⟩ := dvd_trans hX3 hdiv
    have hev := congrArg (Polynomial.aeval M) hq
    simp only [map_sub, map_pow, map_one, map_mul, aeval_X] at hev
    rw [hM3, sub_self, zero_mul, sub_eq_zero] at hev
    have hdet := congrArg Matrix.det hev
    rw [Matrix.det_pow, pow_eq_pow_mod_of_pow_eq_one hM3 n] at hdet
    have hdet1 : (M - 1).det = (3 : ZMod n) := by
      rw [Matrix.det_fin_two]
      simp [M]
      ring
    have hdet2 : (M ^ 2 - 1).det = (3 : ZMod n) := by
      rw [Matrix.det_fin_two]
      simp [M, sq]
      ring
    have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [hdet1] at hdet
    rcases hmod with hm | hm
    · rw [hm, pow_one, hdet1] at hdet
      exact h3ne hdet
    · rw [hm, hdet2] at hdet
      exact h3ne hdet
  · -- Prime p = 5 via 4x4 companion matrix M5 of Phi_5 + Galois conjugation
    have hnot5 : ¬ 5 ∣ n := by
      intro h5n
      have hd : 5 ∣ n.gcd r := Nat.dvd_gcd h5n h5r
      rw [hg] at hd
      omega
    have hX5 : (X ^ 5 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_of_dvd_h2 h5r
    obtain ⟨q, hq⟩ := dvd_trans hX5 hdiv
    have hev := congrArg (Polynomial.aeval (M5 (ZMod n))) hq
    simp only [map_sub, map_pow, map_one, map_mul, aeval_X] at hev
    rw [M5_pow_five, sub_self, zero_mul, sub_eq_zero] at hev
    have hdet := congrArg Matrix.det hev
    rw [Matrix.det_pow, pow_eq_pow_mod_of_pow_eq_one (M5_pow_five (ZMod n)) n,
      det_M5_sub_one (ZMod n)] at hdet
    have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rw [det_M5_pow_sub_one (ZMod n) hmod] at hdet
    exact h5ne hdet
