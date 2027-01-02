import OMAStatements.S_oeis_a127276
import Mathlib

/-!
# Barry's endpoint-modified central-binomial Hankel determinants

Source: Paul Barry, OEIS A127275/A127276. R. J. Mathar proposed the
closed form and generating function. Credit: @connoranderson.
https://oeis.org/A127275
https://oeis.org/A127276

The binomials choose(2i,i+k) expand x^i in the shifted monic Chebyshev basis, which
diagonalizes the central-binomial moment functional, so Vandermonde’s identity factors
the Hankel matrix directly. The two corrections at 0 and 4 have rank one each. Factoring
out the diagonal matrix reduces the remaining determinant to a 2 × 2 one.

The original Chebyshev and Jacobi-operator arguments were
adapted from the proof of MO442285 and the CiglerElevenPolynomials and
CiglerElevenMoments modules of The Omega Institute's TrureTuring project,
Apache License 2.0, revision c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7.
https://github.com/The-Omega-Institute/trureturing/tree/c6adc5ebc6592e960b8eae4d9ac97ef3b07509d7/D5/S3/Combinatorics
-/
namespace OMA.S_oeis_a127276
open Matrix Finset

def weight (i : ℕ) : ℚ := if i=0 then 1 else 2

theorem halve (g : ℕ → ℚ) {i n : ℕ} (h : i ≤ n) :
    ∑ k : Fin (n+1), (2*i).choose (i+k) * weight k * g k
      = ∑ m ∈ range (2*i+1), (2*i).choose m * g (i-m+(m-i)) := by
  have low : ∑ m ∈ range i, (2*i).choose m * g (i-m+(m-i))
      = ∑ k ∈ range i, (2*i).choose (i+(k+1)) * g (k+1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [Nat.choose_symm_of_eq_add (show 2*i = i-1-k+(i+(k+1)) by omega),
      show i-(i-1-k)+(i-1-k-i) = k+1 by omega]
  rw [Fin.sum_univ_eq_sum_range (fun k => (2*i).choose (i+k) * weight k * g k),
    ← sum_subset (range_subset_range.2 (Nat.succ_le_succ h)), sum_range_succ',
    show 2*i+1 = i+(i+1) by omega, sum_range_add, low, sum_range_succ' _ i, ← add_assoc,
    ← sum_add_distrib]
  · congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [show i-(i+(k+1))+(i+(k+1)-i) = k+1 by omega]
      simp [weight]; ring
    · simp [weight]
  · intro k _ hk
    rw [mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem vdm (i j : ℕ) :
    ∑ m ∈ range (2*i+1), (2*i).choose m * (2*j).choose (j+(i-m+(m-i))) = (i+j).centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, mul_add, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr_of_eq_on_inter (fun m _ h => ?_) (fun m _ h => ?_) fun m h h' => ?_ <;>
    simp only [mem_range] at *
  · rw [Nat.choose_eq_zero_of_lt (show 2*j < j+(i-m+(m-i)) by omega), mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (show 2*i < m by omega), zero_mul]
  · congr 1
    rcases le_total m i with _ | _
    · congr 1; omega
    · exact Nat.choose_symm_of_eq_add (by omega)

theorem weights (n : ℕ) :
    ∑ i : Fin (n+1), weight i = 2*n+1 ∧ ∑ i : Fin (n+1), weight i*(-1)^i.val = (-1)^n ∧
      ∏ i : Fin (n+1), weight i = 2^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc (n := n+1), Fin.prod_univ_castSucc (n := n+1),
      Fin.val_castSucc, Fin.val_last, ih, show weight (n+1) = 2 by simp [weight], pow_succ,
      Nat.cast_succ]
    exact ⟨by ring, by ring, trivial⟩

theorem hankel_formula (n : ℕ) : hankel n = 2^n*(1-(n:ℚ)*(n+1)/4) := by
  let B := Matrix.of fun i k : Fin (n+1) => ((2*i.val).choose (i+k) : ℚ)
  let D := diagonal fun i : Fin (n+1) => weight i
  let U : Matrix (Fin (n+1)) (Fin 2) ℚ := .of fun i => ![(-1)^i.val, 1]
  let E : Matrix (Fin 2) (Fin 2) ℚ := !![1/4,0;0,-1/4]
  have col (g : ℕ → ℚ) (i : Fin (n+1)) :
      ∑ k, B i k * weight k * g k = ∑ m ∈ range (2*i+1), (2*i.val).choose m * g (i-m+(m-i)) :=
    halve g i.is_le
  have hB : B.det = 1 := by
    rw [det_of_isLowerTriangular B fun i k (h : i.val < k.val) =>
      Nat.cast_eq_zero.2 (Nat.choose_eq_zero_of_lt (by omega))]
    exact prod_eq_one fun i _ => by simp [B, two_mul]
  have hP : B*D*U = .of fun i => ![0^i.val, 4^i.val] := by
    ext i a
    rw [mul_apply]
    simp only [D, mul_diagonal]
    fin_cases a
    · refine (col (fun k => (-1)^k) i).trans (?_ : _ = (0:ℚ)^i.val)
      calc _ = (-1+1 : ℚ)^(2*i.val) * (-1)^i.val := by
            rw [add_pow, sum_mul]
            refine sum_congr rfl fun m _ => ?_
            rw [neg_one_pow_congr (show Even (i.val-m+(m-i)) ↔ Even (m+i) by
              simp only [Nat.even_iff]; omega), pow_add]
            simp; ring
        _ = _ := by rw [pow_mul, ← mul_pow]; norm_num
    · refine (col (fun _ => 1) i).trans (?_ : _ = (4:ℚ)^i.val)
      simp only [mul_one, ← Nat.cast_sum, Nat.sum_range_choose, pow_mul]
      norm_num
  have hH : (Matrix.of fun i j : Fin (n+1) => term (i+j)) = B*(D*(1+U*(E*Uᵀ*D)))*Bᵀ := by
    rw [show B*(D*(1+U*(E*Uᵀ*D)))*Bᵀ = B*D*Bᵀ + B*D*U*E*(B*D*U)ᵀ by
      simp only [D, transpose_mul, diagonal_transpose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.mul_assoc], hP]
    ext i j
    have h : (B*D*Bᵀ) i j = (i.val+j).centralBinom := by
      rw [mul_apply]
      simp only [D, mul_diagonal, transpose_apply]
      exact (col (fun k => (2*j.val).choose (j+k)) i).trans (by exact_mod_cast vdm i j)
    rw [Matrix.add_apply, h]
    simp [term, E, mul_apply, Fin.sum_univ_two, pow_add]
    ring
  have hM : Uᵀ*(D*U) = !![(2*n+1:ℚ), (-1)^n; (-1)^n, 2*n+1] := by
    rw [← (weights n).1, ← (weights n).2.1]
    ext a b
    rw [mul_apply]
    fin_cases a <;> fin_cases b <;> refine sum_congr rfl fun k _ => ?_ <;>
      rcases neg_one_pow_eq_or ℚ k.val with h | h <;> simp [U, D, h]
  have sq : (-1:ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  rw [hankel, hH, det_mul, det_mul, det_mul, det_transpose, hB,
    show D.det = 2^n from det_diagonal.trans (weights n).2.2, det_one_add_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, hM, det_fin_two]
  simp [E]
  linear_combination (1/16 : ℚ) * sq

open PowerSeries in
theorem closed_generating (f : ℕ→ℚ) (h : ∀ n, f n = 2^n*(1-(n:ℚ)*(n+1)/4)) :
    (1-2*X)^3 * PowerSeries.mk f = (1-4*X)*(1-X) := by
  rw [show (1-2*X : PowerSeries ℚ)^3 * PowerSeries.mk f = PowerSeries.mk f
      - C 6*(X*PowerSeries.mk f) + C 12*(X*(X*PowerSeries.mk f))
      - C 8*(X*(X*(X*PowerSeries.mk f))) by simp only [map_ofNat]; ring,
    show (1-4*X)*(1-X) = (1:PowerSeries ℚ) - C 5*X + C 4*X^2 by simp only [map_ofNat]; ring]
  ext (_|_|_|n) <;> norm_num [coeff_X, h, pow_succ]
  rw [if_neg (by omega)]; ring
end OMA.S_oeis_a127276

theorem OMA.solution : type_of% @OMA.S_oeis_a127276.main :=
  ⟨OMA.S_oeis_a127276.hankel_formula,
   OMA.S_oeis_a127276.closed_generating _ OMA.S_oeis_a127276.hankel_formula⟩
