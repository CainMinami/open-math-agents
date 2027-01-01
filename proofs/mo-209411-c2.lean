import OMAStatements.S_mo_209411_c2
import Mathlib

namespace W4_209411

open Matrix Finset OMA.S_mo_209411_c2

variable {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)

lemma selfadj (hrev : ∀ i j, w i * P i j = w j * P j i) (g h : Fin N → ℝ) :
    ip w g (P *ᵥ h) = ip w (P *ᵥ g) h := by
  unfold ip
  simp only [mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have := hrev j i
  linear_combination (g j * h i) * this

lemma selfadj_pow (hrev : ∀ i j, w i * P i j = w j * P j i) (n : ℕ) (g h : Fin N → ℝ) :
    ip w g ((P ^ n) *ᵥ h) = ip w ((P ^ n) *ᵥ g) h := by
  induction n generalizing g h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, ih, selfadj P w hrev, mulVec_mulVec, ← pow_succ',
      pow_succ]

lemma stationary (hsum : ∀ i, ∑ j, P i j = 1) (hrev : ∀ i j, w i * P i j = w j * P j i)
    (j : Fin N) : ∑ i, w i * P i j = w j := by
  simp_rw [hrev _ j, ← mul_sum, hsum, mul_one]

lemma contraction (hw : ∀ i, 0 < w i) (hP : ∀ i j, 0 ≤ P i j) (hsum : ∀ i, ∑ j, P i j = 1)
    (hrev : ∀ i j, w i * P i j = w j * P j i) (g : Fin N → ℝ) :
    ip w (P *ᵥ g) (P *ᵥ g) ≤ ip w g g := by
  unfold ip
  have hrow : ∀ i, (P *ᵥ g) i ^ 2 ≤ ∑ j, P i j * g j ^ 2 := by
    intro i
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
      (r := fun j => P i j * g j) (f := fun j => P i j) (g := fun j => P i j * g j ^ 2)
      (fun j _ => hP i j) (fun j _ => mul_nonneg (hP i j) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    rw [hsum i, one_mul] at this
    simpa [mulVec, dotProduct] using this
  calc ∑ i, w i * (P *ᵥ g) i * (P *ᵥ g) i = ∑ i, w i * (P *ᵥ g) i ^ 2 := by
        refine sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * ∑ j, P i j * g j ^ 2 := by
        gcongr with i _
        · exact (hw i).le
        · exact hrow i
    _ = ∑ j, (∑ i, w i * P i j) * g j ^ 2 := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ j, w j * g j * g j := by
        refine sum_congr rfl fun j _ => ?_
        rw [stationary P w hsum hrev j]; ring

lemma even_pow (hrev : ∀ i j, w i * P i j = w j * P j i) (f : Fin N → ℝ) (n : ℕ) :
    ip w f ((P ^ (2 * n)) *ᵥ f) = ip w ((P ^ n) *ᵥ f) ((P ^ n) *ᵥ f) := by
  rw [two_mul, pow_add, ← mulVec_mulVec, selfadj_pow P w hrev]

lemma ip_self_nonneg (hw : ∀ i, 0 < w i) (g : Fin N → ℝ) : 0 ≤ ip w g g := by
  unfold ip
  refine sum_nonneg fun i _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (hw i).le (mul_self_nonneg _)

end W4_209411

theorem OMA.solution : type_of% @OMA.S_mo_209411_c2.main := by
  intro N P w hw hP hsum hrev
  refine ⟨W4_209411.selfadj P w hrev, W4_209411.contraction P w hw hP hsum hrev,
    W4_209411.even_pow P w hrev, ?_, ?_⟩
  · intro f n
    rw [W4_209411.even_pow P w hrev]
    exact W4_209411.ip_self_nonneg w hw _
  · intro f n
    rw [W4_209411.even_pow P w hrev, W4_209411.even_pow P w hrev, pow_succ', ← Matrix.mulVec_mulVec]
    exact W4_209411.contraction P w hw hP hsum hrev _
