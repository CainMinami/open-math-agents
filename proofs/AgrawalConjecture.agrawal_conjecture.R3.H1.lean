import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R3

/-
Proof of H1 of AgrawalConjecture.agrawal_conjecture.R3:
1. Base-2 Fermat pseudoprime (`2 ∣ r → (2 : ZMod n) ^ n = 2`):
   evaluating `(X ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)` at `X = -1` (since `X + 1 ∣ X ^ 2 - 1 ∣ X ^ r - 1`)
   with `Odd n` gives `-(2 ^ n) - (-2) = 0` in `ZMod n`.
2. Gaussian-integer Euler-Jacobi obstruction (`4 ∣ r`):
   evaluating via `Polynomial.aeval M` at the `2 × 2` matrix `M = !![0, -1; 1, 0]` (`M ^ 2 = -1`,
   `M ^ 4 = 1`, `(M - 1) ^ 4 = (-4) • 1`) gives `(M - 1) ^ n = M ^ n - 1`; inspecting entry `(1, 0)`
   forces `(-4) ^ (n / 4) = 1` when `n % 4 = 1` and `2 * (-4) ^ (n / 4) = -1` when `n % 4 = 3`.
-/

open Polynomial

private lemma dvd_X_pow_sub_one_of_dvd {R : Type*} [CommRing R] {d r : ℕ} (hd : d ∣ r) :
    (X ^ d - 1 : R[X]) ∣ X ^ r - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ d : R[X]) 1 k

private lemma smul_one_pow {n : ℕ} (c : ZMod n) (k : ℕ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod n))) ^ k =
      (c ^ k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, pow_succ]

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R3.H1 := by
  intro n r _ _ _ hg hdiv hcond
  exfalso
  rcases hcond with ⟨h2r, h2ne⟩ | ⟨h4r, hm1, h4ne⟩ | ⟨h4r, hm3, h4ne⟩
  · -- Base-2 Fermat pseudoprime via X = -1
    have hnot2 : ¬ 2 ∣ n := by
      intro h2n
      have hd : 2 ∣ n.gcd r := Nat.dvd_gcd h2n h2r
      rw [hg] at hd
      omega
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have hX2 : (X ^ 2 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_of_dvd h2r
    have hXp1 : (X + 1 : (ZMod n)[X]) ∣ X ^ 2 - 1 := ⟨X - 1, by ring⟩
    obtain ⟨q, hq⟩ := dvd_trans (dvd_trans hXp1 hX2) hdiv
    have hev := congrArg (Polynomial.eval (-1 : ZMod n)) hq
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_mul] at hev
    have hm1_eval : (-1 + 1 : ZMod n) = 0 := by ring
    rw [hm1_eval, zero_mul] at hev
    have hm2 : (-1 - 1 : ZMod n) = -(2 : ZMod n) := by ring
    rw [hm2, hodd.neg_pow, hodd.neg_one_pow] at hev
    apply h2ne
    have hsum : -((2 : ZMod n) ^ n) + 2 = 0 := by
      calc -((2 : ZMod n) ^ n) + 2 = -((2 : ZMod n) ^ n) - (-1 - 1) := by ring
        _ = 0 := hev
    exact neg_add_eq_zero.mp hsum
  · -- Gaussian matrix M4, n % 4 = 1
    let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![0, -1; 1, 0]
    have hM2 : M ^ 2 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hM4 : M ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hM2]
      simp
    have hX4 : (X ^ 4 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_of_dvd h4r
    obtain ⟨q, hq⟩ := dvd_trans hX4 hdiv
    have hev := congrArg (Polynomial.aeval M) hq
    simp only [map_sub, map_pow, map_one, map_mul, aeval_X] at hev
    rw [hM4, sub_self, zero_mul, sub_eq_zero] at hev
    have hMm1_sq : (M - 1) ^ 2 = (-2 : ZMod n) • M := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hMm1_4 : (M - 1) ^ 4 = (-4 : ZMod n) • (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hMm1_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)
    let k : ℕ := n / 4
    have hn_eq : n = 4 * k + 1 := by omega
    have hpow : ∀ m : ℕ, m = 4 * k + 1 →
        (M - 1) ^ m = ((-4 : ZMod n) ^ k) • (M - 1) ∧ M ^ m - 1 = M - 1 := by
      rintro _ rfl
      refine ⟨?_, ?_⟩
      · rw [pow_succ, pow_mul, hMm1_4, smul_one_pow, smul_mul_assoc, one_mul]
      · rw [pow_succ, pow_mul, hM4, one_pow, one_mul]
    obtain ⟨hlhs, hrhs⟩ := hpow n hn_eq
    rw [hlhs, hrhs] at hev
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod n) => A 1 0) hev
    simp [M] at h10
    exact h4ne h10
  · -- Gaussian matrix M4, n % 4 = 3
    let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![0, -1; 1, 0]
    have hM2 : M ^ 2 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
    have hM4 : M ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hM2]
      simp
    have hX4 : (X ^ 4 - 1 : (ZMod n)[X]) ∣ X ^ r - 1 := dvd_X_pow_sub_one_of_dvd h4r
    obtain ⟨q, hq⟩ := dvd_trans hX4 hdiv
    have hev := congrArg (Polynomial.aeval M) hq
    simp only [map_sub, map_pow, map_one, map_mul, aeval_X] at hev
    rw [hM4, sub_self, zero_mul, sub_eq_zero] at hev
    have hMm1_sq : (M - 1) ^ 2 = (-2 : ZMod n) • M := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hMm1_3 : (M - 1) ^ 3 = (2 : ZMod n) • (M + 1) := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hMm1_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hMm1_4 : (M - 1) ^ 4 = (-4 : ZMod n) • (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hMm1_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)
    let k : ℕ := n / 4
    have hn_eq : n = 4 * k + 3 := by omega
    have hpow : ∀ m : ℕ, m = 4 * k + 3 →
        (M - 1) ^ m = ((2 : ZMod n) * ((-4 : ZMod n) ^ k)) • (M + 1) ∧ M ^ m - 1 = -(M + 1) := by
      rintro _ rfl
      refine ⟨?_, ?_⟩
      · rw [pow_add, pow_mul, hMm1_4, smul_one_pow, hMm1_3, smul_mul_assoc, one_mul, smul_smul,
          mul_comm]
      · rw [pow_add, pow_mul, hM4, one_pow, one_mul, show (3 : ℕ) = 2 + 1 by decide, pow_succ, hM2]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M]
    obtain ⟨hlhs, hrhs⟩ := hpow n hn_eq
    rw [hlhs, hrhs] at hev
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod n) => A 1 0) hev
    simp [M] at h10
    exact h4ne h10
