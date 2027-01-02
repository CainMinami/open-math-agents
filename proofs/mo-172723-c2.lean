import OMAStatements.S_mo_172723_c2
import Mathlib

namespace CubeScoreAux

open OMA.S_mo_172723_c2

/-- AM-GM: if `∑ yᵢ² = n` then `|∏ yᵢ| ≤ 1`. -/
lemma abs_prod_le_one {n : ℕ} (y : Fin n → ℝ) (hy : ∑ i, y i ^ 2 = n) : |∏ i, y i| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ => (1 : ℝ) / n) (fun i => y i ^ 2) (fun _ _ => by positivity)
    (by simp [Finset.card_univ]; field_simp) (fun i _ => sq_nonneg (y i))
  rw [← Finset.mul_sum, hy, one_div_mul_cancel hnR.ne',
    Real.finsetProd_rpow _ _ (fun i _ => sq_nonneg (y i))] at h
  have hP : 0 ≤ ∏ i, y i ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg (y i))
  have hP1 : ∏ i, y i ^ 2 ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have := Real.one_lt_rpow hc (by positivity : (0 : ℝ) < 1 / n)
    linarith
  have hsq : |∏ i, y i| ^ 2 ≤ 1 := by
    rw [sq_abs, ← Finset.prod_pow]; exact hP1
  nlinarith [abs_nonneg (∏ i, y i)]

lemma norm_sq_mulVec {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1)
    (x : Fin n → Bool) :
    ∑ i, (O.mulVec (fun j => if x j then (1 : ℝ) else -1)) i ^ 2 = n := by
  set v : Fin n → ℝ := fun j => if x j then 1 else -1
  have h1 : ∑ i, (O.mulVec v) i ^ 2 = (O.mulVec v) ⬝ᵥ (O.mulVec v) := by
    simp [dotProduct, sq]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]
  have h2 : ∀ j, v j * v j = 1 := by intro j; simp only [v]; split_ifs <;> norm_num
  simp [dotProduct, h2]

lemma score_le {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1) :
    cubeScore O ≤ 1 := by
  unfold cubeScore
  rw [div_le_one (by positivity)]
  calc ∑ x : Fin n → Bool, |∏ i : Fin n, (O.mulVec (fun j => if x j then 1 else -1)) i|
      ≤ ∑ _x : Fin n → Bool, (1 : ℝ) :=
        Finset.sum_le_sum (fun x _ => abs_prod_le_one _ (norm_sq_mulVec O hO x))
    _ = 2 ^ n := by simp

lemma score_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    cubeScore (Matrix.of fun i j => if σ i = j then ε i else 0) = 1 := by
  unfold cubeScore
  have hrow : ∀ (x : Fin n → Bool) i,
      |(Matrix.mulVec (Matrix.of fun i j => if σ i = j then ε i else 0)
        (fun j => if x j then (1 : ℝ) else -1)) i| = 1 := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases hε i with h | h <;> rw [h] <;> split_ifs <;> norm_num
  have : ∀ x : Fin n → Bool, |∏ i : Fin n,
      (Matrix.mulVec (Matrix.of fun i j => if σ i = j then ε i else 0)
        (fun j => if x j then (1 : ℝ) else -1)) i| = 1 := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => hrow x i)
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (by positivity)

end CubeScoreAux

theorem OMA.solution : type_of% @OMA.S_mo_172723_c2.main :=
  ⟨fun _ O hO => CubeScoreAux.score_le O hO, fun _ σ ε hε => CubeScoreAux.score_perm σ ε hε⟩
