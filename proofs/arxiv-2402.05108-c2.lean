import OMAStatements.S_arxiv_2402_05108_c2
import Mathlib

/-!
Proof of arxiv-2402.05108-c2. Source of the result: J. Douçot and A. Hohl, Proposition 6.5 of
https://arxiv.org/abs/2402.05108 (the paper says that well-definedness and symplecticity are checked by direct
computation); the two-form is that of P. Boalch, https://arxiv.org/abs/1111.6228.

Plan. (1) Over any commutative ring the matrix equation `h S_10 ... S_1 = 1` is solved: `τ = 1` (determinant), and with
`a = s_6, b = s_9, c = s_5, d = s_7, e = s_8` it is equivalent to `s_1 = -a, s_2 = -d, s_3 = -e, s_4 = -b, s_10 = -c` and
`c = 1 + a b, d = 1 - a e, e = b d - 1`; the same three equations describe the rank 2 side for
`t = (-a, -b, d, -c, -e)`. So the map is bijective on points over every ring; over the dual numbers this gives the
tangent spaces. (2) The two-form is `1/2 * sum of (v_k (R_k(u))_(ji) - u_k (R_k(v))_(ji))` with `R_k = dC_k C_k^(-1)`, which
satisfies a simple recursion. (3) Where `c` is not 0 both two-forms equal `da ∧ db / c`; where `c = 0` both equal
`dc ∧ dd`. This gives the equality of the forms and the nondegeneracy.
-/

namespace C2Proof

open Matrix OMA.S_arxiv_2402_05108_c2

lemma partialProduct_succ {n m : ℕ} (Θ : StokesShape n m) {R : Type} [CommRing R] (s : Fin m → R) (k : ℕ)
    (hk : k < m) :
    partialProduct Θ s (k + 1) = stokesMatrix Θ s ⟨k, hk⟩ * partialProduct Θ s k := by
  simp [partialProduct, hk]

lemma map_snd_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (DualNumber ℂ)) :
    (X * Y).map TrivSqZeroExt.snd =
      X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.snd + X.map TrivSqZeroExt.snd * Y.map TrivSqZeroExt.fst := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib]

lemma map_fst_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) (DualNumber ℂ)) :
    (X * Y).map TrivSqZeroExt.fst = X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.fst := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]

lemma stokes_fst {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : Fin m) :
    (stokesMatrix Θ (infinitesimal p u).2 k).map TrivSqZeroExt.fst = stokesMatrix Θ p.2 k := by
  ext i j
  simp only [stokesMatrix, infinitesimal, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
    TrivSqZeroExt.fst_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma stokes_snd {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : Fin m) :
    (stokesMatrix Θ (infinitesimal p u).2 k).map TrivSqZeroExt.snd =
      Matrix.single (Θ.arrow k).1 (Θ.arrow k).2 (u.2 k) := by
  ext i j
  simp only [stokesMatrix, infinitesimal, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
    TrivSqZeroExt.snd_add]
  have h1 : TrivSqZeroExt.snd (if i = j then (1 : DualNumber ℂ) else 0) = 0 := by split_ifs <;> simp
  rw [h1, zero_add]
  split_ifs <;> simp

lemma partialProduct_fst {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) :
    (partialProduct Θ (infinitesimal p u).2 k).map TrivSqZeroExt.fst = partialProduct Θ p.2 k := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [partialProduct, Matrix.one_apply, h]
  | succ k ih =>
    by_cases hk : k < m
    · rw [partialProduct_succ _ _ _ hk, partialProduct_succ _ _ _ hk, map_fst_mul, ih, stokes_fst]
    · simpa [partialProduct, hk] using ih

lemma dPartialProduct_zero {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) :
    dPartialProduct Θ p u 0 = 0 := by
  ext i j
  by_cases h : i = j <;> simp [dPartialProduct, partialProduct, Matrix.one_apply, h]

lemma dPartialProduct_succ {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) (hk : k < m) :
    dPartialProduct Θ p u (k + 1) = stokesMatrix Θ p.2 ⟨k, hk⟩ * dPartialProduct Θ p u k +
      Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (u.2 ⟨k, hk⟩) * partialProduct Θ p.2 k := by
  unfold dPartialProduct
  rw [partialProduct_succ _ _ _ hk, map_snd_mul, stokes_fst, stokes_snd, partialProduct_fst]

/-- inverse of a Stokes matrix -/
lemma stokes_inv {n m : ℕ} (Θ : StokesShape n m) (s : Fin m → ℂ) (k : Fin m)
    (h : (Θ.arrow k).1 ≠ (Θ.arrow k).2) :
    (1 - Matrix.single (Θ.arrow k).1 (Θ.arrow k).2 (s k)) * stokesMatrix Θ s k = 1 := by
  unfold stokesMatrix
  rw [sub_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  abel

lemma isUnit_partialProduct {n m : ℕ} (Θ : StokesShape n m) (h : ∀ k, (Θ.arrow k).1 ≠ (Θ.arrow k).2)
    (s : Fin m → ℂ) (k : ℕ) : IsUnit (partialProduct Θ s k).det := by
  induction k with
  | zero => simp [partialProduct]
  | succ k ih =>
    by_cases hk : k < m
    · rw [partialProduct_succ _ _ _ hk, Matrix.det_mul]
      refine IsUnit.mul ?_ ih
      have := congrArg Matrix.det (stokes_inv Θ s ⟨k, hk⟩ (h _))
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this)
    · simpa [partialProduct, hk] using ih

/-- right logarithmic derivative of the partial product -/
noncomputable def Rlog {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  dPartialProduct Θ p u k * (partialProduct Θ p.2 k)⁻¹

lemma Rlog_zero {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) : Rlog Θ p u 0 = 0 := by
  rw [Rlog, dPartialProduct_zero, zero_mul]

lemma Rlog_succ {n m : ℕ} (Θ : StokesShape n m) (p u : ℂ × (Fin m → ℂ)) (k : ℕ) (hk : k < m)
    (h : ∀ k, (Θ.arrow k).1 ≠ (Θ.arrow k).2) :
    Rlog Θ p u (k + 1) =
      Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (u.2 ⟨k, hk⟩) +
      (1 + Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (p.2 ⟨k, hk⟩)) * Rlog Θ p u k *
      (1 - Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (p.2 ⟨k, hk⟩)) := by
  have hS := stokes_inv Θ p.2 ⟨k, hk⟩ (h _)
  have hSi : (stokesMatrix Θ p.2 ⟨k, hk⟩)⁻¹ =
      1 - Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (p.2 ⟨k, hk⟩) := Matrix.inv_eq_left_inv hS
  have hC := Matrix.mul_nonsing_inv _ (isUnit_partialProduct Θ h p.2 k)
  unfold Rlog
  rw [dPartialProduct_succ _ _ _ _ hk, partialProduct_succ _ _ _ hk, Matrix.mul_inv_rev, hSi, add_mul]
  rw [add_comm]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (partialProduct Θ p.2 k), hC, one_mul, mul_sub, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ (h _).symm, sub_zero]
  · simp only [stokesMatrix, Matrix.mul_assoc]

lemma maurerCartan_succ {n m : ℕ} (Θ : StokesShape n m) (p v : ℂ × (Fin m → ℂ)) (k : ℕ) (hk : k < m)
    (h : ∀ k, (Θ.arrow k).1 ≠ (Θ.arrow k).2) :
    maurerCartan Θ p v (k + 1) = maurerCartan Θ p v k +
      (partialProduct Θ p.2 k)⁻¹ * (Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (v.2 ⟨k, hk⟩) *
        partialProduct Θ p.2 k) := by
  have hS := stokes_inv Θ p.2 ⟨k, hk⟩ (h _)
  have hSi : (stokesMatrix Θ p.2 ⟨k, hk⟩)⁻¹ =
      1 - Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (p.2 ⟨k, hk⟩) := Matrix.inv_eq_left_inv hS
  unfold maurerCartan
  rw [dPartialProduct_succ _ _ _ _ hk, partialProduct_succ _ _ _ hk, Matrix.mul_inv_rev, hSi, Matrix.mul_assoc,
    mul_add, ← Matrix.mul_assoc _ (stokesMatrix _ _ _), hS, one_mul, mul_add]
  congr 2
  rw [← Matrix.mul_assoc, sub_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ (h _).symm, sub_zero]

lemma trace_step {n m : ℕ} (Θ : StokesShape n m) (p u v : ℂ × (Fin m → ℂ)) (k : ℕ) (hk : k < m)
    (h : ∀ k, (Θ.arrow k).1 ≠ (Θ.arrow k).2) :
    Matrix.trace (maurerCartan Θ p u k * maurerCartan Θ p v (k + 1)) =
      Matrix.trace (maurerCartan Θ p u k * maurerCartan Θ p v k) +
      v.2 ⟨k, hk⟩ * Rlog Θ p u k (Θ.arrow ⟨k, hk⟩).2 (Θ.arrow ⟨k, hk⟩).1 := by
  rw [maurerCartan_succ _ _ _ _ hk h, mul_add, Matrix.trace_add]
  congr 1
  have hC := Matrix.mul_nonsing_inv _ (isUnit_partialProduct Θ h p.2 k)
  set C := partialProduct Θ p.2 k
  set E := Matrix.single (Θ.arrow ⟨k, hk⟩).1 (Θ.arrow ⟨k, hk⟩).2 (v.2 ⟨k, hk⟩)
  have : maurerCartan Θ p u k * (C⁻¹ * (E * C)) = C⁻¹ * ((Rlog Θ p u k * E) * C) := by
    simp only [maurerCartan, Rlog, Matrix.mul_assoc]; rfl
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hC, mul_one, Matrix.trace_mul_comm]
  rw [Matrix.trace_single_mul]
  simp

lemma twoForm_eq {n m : ℕ} (Θ : StokesShape n m) (p u v : ℂ × (Fin m → ℂ))
    (h : ∀ k, (Θ.arrow k).1 ≠ (Θ.arrow k).2) :
    twoForm Θ p u v = (1 / 2) * ∑ k : Fin m,
      (v.2 k * Rlog Θ p u k (Θ.arrow k).2 (Θ.arrow k).1 - u.2 k * Rlog Θ p v k (Θ.arrow k).2 (Θ.arrow k).1) := by
  unfold twoForm
  congr 1
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_step _ _ _ _ _ k.2 h, trace_step _ _ _ _ _ k.2 h, Matrix.trace_mul_comm (maurerCartan Θ p v k)]
  simp only [Fin.eta]
  ring


lemma R53_0 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 0 = !![0, 0, 0; 0, 0, 0; 0, 0, 0] := by
  rw [Rlog_zero]; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma R53_1 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 1 = !![0, 0, 0; 0, 0, 0; -ua, 0, 0] := by
  rw [Rlog_succ slopeFiveThirds _ _ 0 (by norm_num) (by decide), R53_0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_2 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 2 = !![0, 0, 0; 0, 0, 0; -ua, -ud, 0] := by
  rw [Rlog_succ slopeFiveThirds _ _ 1 (by norm_num) (by decide), R53_1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_3 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 3 = !![0, -ue, 0; 0, 0, 0; -ua, -e*ua - ud, 0] := by
  rw [Rlog_succ slopeFiveThirds _ _ 2 (by norm_num) (by decide), R53_2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_4 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 4 = !![b*ua, b*e*ua + b*ud - ue, b^2*ua - ub; 0, 0, 0; -ua, -e*ua - ud, -b*ua] := by
  rw [Rlog_succ slopeFiveThirds _ _ 3 (by norm_num) (by decide), R53_3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_5 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 5 = !![b*ua, b*e*ua + b*ud - ue, b^2*ua - b*c*e*ua - b*c*ud + c*ue - ub; -c*ua, -c*e*ua - c*ud, -b*c*ua + c^2*e*ua + c^2*ud + uc; -ua, -e*ua - ud, -b*ua + c*e*ua + c*ud] := by
  rw [Rlog_succ slopeFiveThirds _ _ 4 (by norm_num) (by decide), R53_4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_6 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 6 = !![-a*b*e*ua - a*b*ud + a*ue + b*ua, b*e*ua + b*ud - ue, b^2*ua - b*c*e*ua - b*c*ud + c*ue - ub; -a^2*b*e*ua - a^2*b*ud + a^2*ue + a*b*ua + a*c*e*ua + a*c*ud - c*ua + ua, a*b*e*ua + a*b*ud - a*ue - c*e*ua - c*ud, a*b^2*ua - a*b*c*e*ua - a*b*c*ud + a*c*ue - a*ub - b*c*ua + c^2*e*ua + c^2*ud + uc; a*e*ua + a*ud - ua, -e*ua - ud, -b*ua + c*e*ua + c*ud] := by
  rw [Rlog_succ slopeFiveThirds _ _ 5 (by norm_num) (by decide), R53_5]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_7 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 7 = !![-a*b*e*ua - a*b*ud + a*ue - b^2*d*ua + b*c*d*e*ua + b*c*d*ud + b*ua - c*d*ue + d*ub, b*e*ua + b*ud - ue, b^2*ua - b*c*e*ua - b*c*ud + c*ue - ub; -a^2*b*e*ua - a^2*b*ud + a^2*ue - a*b^2*d*ua + a*b*c*d*e*ua + a*b*c*d*ud + a*b*ua - a*c*d*ue + a*c*e*ua + a*c*ud + a*d*ub + b*c*d*ua - c^2*d*e*ua - c^2*d*ud - c*ua - d*uc + ua, a*b*e*ua + a*b*ud - a*ue - c*e*ua - c*ud, a*b^2*ua - a*b*c*e*ua - a*b*c*ud + a*c*ue - a*ub - b*c*ua + c^2*e*ua + c^2*ud + uc; -a*b*d*e*ua - a*b*d*ud + a*d*ue + a*e*ua + a*ud - b^2*d^2*ua + b*c*d^2*e*ua + b*c*d^2*ud + 2*b*d*ua - c*d^2*ue - c*d*e*ua - c*d*ud + d^2*ub - ua + ud, b*d*e*ua + b*d*ud - d*ue - e*ua - ud, b^2*d*ua - b*c*d*e*ua - b*c*d*ud - b*ua + c*d*ue + c*e*ua + c*ud - d*ub] := by
  rw [Rlog_succ slopeFiveThirds _ _ 6 (by norm_num) (by decide), R53_6]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_8 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 8 = !![-a*b*e*ua - a*b*ud + a*ue - b^2*d*ua + b*c*d*e*ua + b*c*d*ud + b*ua - c*d*ue + d*ub, -b^2*e*ua + b*c*e^2*ua + b*c*e*ud + b*e*ua + b*ud - c*e*ue + e*ub - ue, b^2*ua - b*c*e*ua - b*c*ud + c*ue - ub; -a^2*b*e*ua - a^2*b*ud + a^2*ue - a*b^2*d*ua + a*b*c*d*e*ua + a*b*c*d*ud + a*b*ua - a*c*d*ue + a*c*e*ua + a*c*ud + a*d*ub + b*c*d*ua - c^2*d*e*ua - c^2*d*ud - c*ua - d*uc + ua, -a*b^2*e*ua + a*b*c*e^2*ua + a*b*c*e*ud + a*b*e*ua + a*b*ud - a*c*e*ue + a*e*ub - a*ue + b*c*e*ua - c^2*e^2*ua - c^2*e*ud - c*e*ua - c*ud - e*uc, a*b^2*ua - a*b*c*e*ua - a*b*c*ud + a*c*ue - a*ub - b*c*ua + c^2*e*ua + c^2*ud + uc; -a^2*b*e^2*ua - a^2*b*e*ud + a^2*e*ue - a*b^2*d*e*ua + a*b*c*d*e^2*ua + a*b*c*d*e*ud - a*b*d*e*ua - a*b*d*ud + a*b*e*ua - a*c*d*e*ue + a*c*e^2*ua + a*c*e*ud + a*d*e*ub + a*d*ue + a*e*ua + a*ud - b^2*d^2*ua + b*c*d^2*e*ua + b*c*d^2*ud + b*c*d*e*ua + 2*b*d*ua - c^2*d*e^2*ua - c^2*d*e*ud - c*d^2*ue - c*d*e*ua - c*d*ud - c*e*ua + d^2*ub - d*e*uc + e*ua - ua + ud, -a*b^2*e^2*ua + a*b*c*e^3*ua + a*b*c*e^2*ud + a*b*e^2*ua + a*b*e*ud - a*c*e^2*ue + a*e^2*ub - a*e*ue - b^2*d*e*ua + b*c*d*e^2*ua + b*c*d*e*ud + b*c*e^2*ua + b*d*e*ua + b*d*ud + b*e*ua - c^2*e^3*ua - c^2*e^2*ud - c*d*e*ue - 2*c*e^2*ua - 2*c*e*ud + d*e*ub - d*ue - e^2*uc - e*ua - ud + ue, a*b^2*e*ua - a*b*c*e^2*ua - a*b*c*e*ud + a*c*e*ue - a*e*ub + b^2*d*ua - b*c*d*e*ua - b*c*d*ud - b*c*e*ua - b*ua + c^2*e^2*ua + c^2*e*ud + c*d*ue + c*e*ua + c*ud - d*ub + e*uc] := by
  rw [Rlog_succ slopeFiveThirds _ _ 7 (by norm_num) (by decide), R53_7]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R52_0 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 0 = !![0, 0; 0, 0] := by
  rw [Rlog_zero]; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma R52_1 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 1 = !![0, 0; -ua, 0] := by
  rw [Rlog_succ slopeFiveHalves _ _ 0 (by norm_num) (by decide), R52_0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveHalves, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R52_2 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 2 = !![b*ua, b^2*ua - ub; -ua, -b*ua] := by
  rw [Rlog_succ slopeFiveHalves _ _ 1 (by norm_num) (by decide), R52_1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveHalves, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R52_3 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 3 = !![-b^2*d*ua + b*ua + d*ub, b^2*ua - ub; -b^2*d^2*ua + 2*b*d*ua + d^2*ub - ua + ud, b^2*d*ua - b*ua - d*ub] := by
  rw [Rlog_succ slopeFiveHalves _ _ 2 (by norm_num) (by decide), R52_2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveHalves, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R52_4 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 4 = !![b^2*c*d^2*ua - b^2*d*ua - 2*b*c*d*ua + b*ua - c*d^2*ub + c*ua - c*ud + d*ub, b^2*c^2*d^2*ua - 2*b^2*c*d*ua + b^2*ua - 2*b*c^2*d*ua + 2*b*c*ua - c^2*d^2*ub + c^2*ua - c^2*ud + 2*c*d*ub - ub - uc; -b^2*d^2*ua + 2*b*d*ua + d^2*ub - ua + ud, -b^2*c*d^2*ua + b^2*d*ua + 2*b*c*d*ua - b*ua + c*d^2*ub - c*ua + c*ud - d*ub] := by
  rw [Rlog_succ slopeFiveHalves _ _ 3 (by norm_num) (by decide), R52_3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slopeFiveHalves, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply] <;> ring

lemma R53_9 (a b c d e ua ub uc ud ue : ℂ) :
    Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 9 2 0 = -a^2*b*e^2*ua - a^2*b*e*ud + a^2*e*ue - a*b^2*d*e*ua + a*b*c*d*e^2*ua + a*b*c*d*e*ud - a*b*d*e*ua - a*b*d*ud + a*b*e*ua - a*c*d*e*ue + a*c*e^2*ua + a*c*e*ud + a*d*e*ub + a*d*ue + a*e*ua + a*ud - b^2*d^2*ua + b*c*d^2*e*ua + b*c*d^2*ud + b*c*d*e*ua + 2*b*d*ua - c^2*d*e^2*ua - c^2*d*e*ud - c*d^2*ue - c*d*e*ua - c*d*ud - c*e*ua + d^2*ub - d*e*uc + e*ua - ua + ud := by
  rw [Rlog_succ slopeFiveThirds _ _ 8 (by norm_num) (by decide), R53_8]
  simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply]

lemma sum_ten (f : Fin 10 → ℂ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

lemma form53 (a b c d e ua ub uc ud ue va vb vc vd ve : ℂ) :
    twoForm slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) =
      (1 / 2) * (a^2*b*e^2*ua*vc - a^2*b*e^2*uc*va - a^2*b*e*ua*vb + a^2*b*e*ub*va - a^2*b*e*uc*vd + a^2*b*e*ud*vc + a^2*b*ub*vd - a^2*b*ud*vb + a^2*e*uc*ve - a^2*e*ue*vc - a^2*ub*ve + a^2*ue*vb + a*b^2*d*e*ua*vc - a*b^2*d*e*uc*va - a*b^2*d*ua*vb + a*b^2*d*ub*va + a*b^2*ua*ve - a*b^2*ue*va - a*b*c*d*e^2*ua*vc + a*b*c*d*e^2*uc*va + a*b*c*d*e*ua*vb - a*b*c*d*e*ub*va + a*b*c*d*e*uc*vd - a*b*c*d*e*ud*vc - a*b*c*d*ub*vd + a*b*c*d*ud*vb - a*b*c*e*ua*ve + a*b*c*e*ue*va - a*b*c*ud*ve + a*b*c*ue*vd + a*b*d*e*ua*vc - a*b*d*e*uc*va - a*b*d*uc*vd + a*b*d*ud*vc - a*b*e*ua*vc + a*b*e*uc*va + a*b*ua*vb - a*b*ub*va - a*c*d*e*uc*ve + a*c*d*e*ue*vc + a*c*d*ub*ve - a*c*d*ue*vb - a*c*e^2*ua*vc + a*c*e^2*uc*va + a*c*e*ua*vb - a*c*e*ub*va + a*c*e*uc*vd - a*c*e*ud*vc - a*c*ub*vd + a*c*ud*vb - a*d*e*ub*vc + a*d*e*uc*vb + a*d*uc*ve - a*d*ue*vc - a*e*ua*vc + a*e*uc*va - a*ub*ve + a*uc*vd - a*ud*vc + a*ue*vb + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ud*va - b*c*d^2*e*ua*vc + b*c*d^2*e*uc*va + b*c*d^2*uc*vd - b*c*d^2*ud*vc - b*c*d*e*ua*vc + b*c*d*e*uc*va + b*c*d*ua*vb - b*c*d*ub*va - b*c*e*ua*vd + b*c*e*ud*va - b*c*ua*ve + b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va - b*ua*vd + b*ud*va + c^2*d*e^2*ua*vc - c^2*d*e^2*uc*va - c^2*d*e*ua*vb + c^2*d*e*ub*va - c^2*d*e*uc*vd + c^2*d*e*ud*vc + c^2*d*ub*vd - c^2*d*ud*vb + c^2*e*ua*ve - c^2*e*ue*va + c^2*ud*ve - c^2*ue*vd - c*d^2*uc*ve + c*d^2*ue*vc + c*d*e*ua*vc - c*d*e*uc*va - c*d*uc*vd + c*d*ud*vc + c*e*ua*vc - c*e*uc*va - c*ua*vb + c*ub*va - c*ud*ve + c*ue*vd - d^2*ub*vc + d^2*uc*vb + d*ub*vc - d*uc*vb - 2*e*ua*vc + 2*e*uc*va + 2*ua*vb + ua*vc + ua*ve - 2*ub*va - ub*vd - uc*va + 2*uc*vd + uc*ve + ud*vb - 2*ud*vc - ue*va - ue*vc) := by
  have hU0 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 0 0 2 = 0 := congrFun₂ (R53_0 a b c d e ua ub uc ud ue) 0 2
  have hV0 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 0 0 2 = 0 := congrFun₂ (R53_0 a b c d e va vb vc vd ve) 0 2
  have hU1 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 1 1 2 = 0 := congrFun₂ (R53_1 a b c d e ua ub uc ud ue) 1 2
  have hV1 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 1 1 2 = 0 := congrFun₂ (R53_1 a b c d e va vb vc vd ve) 1 2
  have hU2 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 2 1 0 = 0 := congrFun₂ (R53_2 a b c d e ua ub uc ud ue) 1 0
  have hV2 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 2 1 0 = 0 := congrFun₂ (R53_2 a b c d e va vb vc vd ve) 1 0
  have hU3 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 3 2 0 = -ua := congrFun₂ (R53_3 a b c d e ua ub uc ud ue) 2 0
  have hV3 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 3 2 0 = -va := congrFun₂ (R53_3 a b c d e va vb vc vd ve) 2 0
  have hU4 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 4 2 1 = -e*ua - ud := congrFun₂ (R53_4 a b c d e ua ub uc ud ue) 2 1
  have hV4 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 4 2 1 = -e*va - vd := congrFun₂ (R53_4 a b c d e va vb vc vd ve) 2 1
  have hU5 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 5 0 1 = b*e*ua + b*ud - ue := congrFun₂ (R53_5 a b c d e ua ub uc ud ue) 0 1
  have hV5 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 5 0 1 = b*e*va + b*vd - ve := congrFun₂ (R53_5 a b c d e va vb vc vd ve) 0 1
  have hU6 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 6 0 2 = b^2*ua - b*c*e*ua - b*c*ud + c*ue - ub := congrFun₂ (R53_6 a b c d e ua ub uc ud ue) 0 2
  have hV6 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 6 0 2 = b^2*va - b*c*e*va - b*c*vd + c*ve - vb := congrFun₂ (R53_6 a b c d e va vb vc vd ve) 0 2
  have hU7 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 7 1 2 = a*b^2*ua - a*b*c*e*ua - a*b*c*ud + a*c*ue - a*ub - b*c*ua + c^2*e*ua + c^2*ud + uc := congrFun₂ (R53_7 a b c d e ua ub uc ud ue) 1 2
  have hV7 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 7 1 2 = a*b^2*va - a*b*c*e*va - a*b*c*vd + a*c*ve - a*vb - b*c*va + c^2*e*va + c^2*vd + vc := congrFun₂ (R53_7 a b c d e va vb vc vd ve) 1 2
  have hU8 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 8 1 0 = -a^2*b*e*ua - a^2*b*ud + a^2*ue - a*b^2*d*ua + a*b*c*d*e*ua + a*b*c*d*ud + a*b*ua - a*c*d*ue + a*c*e*ua + a*c*ud + a*d*ub + b*c*d*ua - c^2*d*e*ua - c^2*d*ud - c*ua - d*uc + ua := congrFun₂ (R53_8 a b c d e ua ub uc ud ue) 1 0
  have hV8 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 8 1 0 = -a^2*b*e*va - a^2*b*vd + a^2*ve - a*b^2*d*va + a*b*c*d*e*va + a*b*c*d*vd + a*b*va - a*c*d*ve + a*c*e*va + a*c*vd + a*d*vb + b*c*d*va - c^2*d*e*va - c^2*d*vd - c*va - d*vc + va := congrFun₂ (R53_8 a b c d e va vb vc vd ve) 1 0
  have hU9 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 9 2 0 = -a^2*b*e^2*ua - a^2*b*e*ud + a^2*e*ue - a*b^2*d*e*ua + a*b*c*d*e^2*ua + a*b*c*d*e*ud - a*b*d*e*ua - a*b*d*ud + a*b*e*ua - a*c*d*e*ue + a*c*e^2*ua + a*c*e*ud + a*d*e*ub + a*d*ue + a*e*ua + a*ud - b^2*d^2*ua + b*c*d^2*e*ua + b*c*d^2*ud + b*c*d*e*ua + 2*b*d*ua - c^2*d*e^2*ua - c^2*d*e*ud - c*d^2*ue - c*d*e*ua - c*d*ud - c*e*ua + d^2*ub - d*e*uc + e*ua - ua + ud := R53_9 _ _ _ _ _ _ _ _ _ _
  have hV9 : Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 9 2 0 = -a^2*b*e^2*va - a^2*b*e*vd + a^2*e*ve - a*b^2*d*e*va + a*b*c*d*e^2*va + a*b*c*d*e*vd - a*b*d*e*va - a*b*d*vd + a*b*e*va - a*c*d*e*ve + a*c*e^2*va + a*c*e*vd + a*d*e*vb + a*d*ve + a*e*va + a*vd - b^2*d^2*va + b*c*d^2*e*va + b*c*d^2*vd + b*c*d*e*va + 2*b*d*va - c^2*d*e^2*va - c^2*d*e*vd - c*d^2*ve - c*d*e*va - c*d*vd - c*e*va + d^2*vb - d*e*vc + e*va - va + vd := R53_9 _ _ _ _ _ _ _ _ _ _
  rw [twoForm_eq _ _ _ _ (by decide), sum_ten]
  change (1 / 2) * (((-va) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 0 0 2 - (-ua) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 0 0 2) + ((-vd) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 1 1 2 - (-ud) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 1 1 2) + ((-ve) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 2 1 0 - (-ue) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 2 1 0) + ((-vb) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 3 2 0 - (-ub) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 3 2 0) + ((vc) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 4 2 1 - (uc) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 4 2 1) + ((va) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 5 0 1 - (ua) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 5 0 1) + ((vd) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 6 0 2 - (ud) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 6 0 2) + ((ve) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 7 1 2 - (ue) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 7 1 2) + ((vb) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 8 1 0 - (ub) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 8 1 0) + ((-vc) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) 9 2 0 - (-uc) * Rlog slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) 9 2 0)) = _
  rw [hU0, hV0, hU1, hV1, hU2, hV2, hU3, hV3, hU4, hV4, hU5, hV5, hU6, hV6, hU7, hV7, hU8, hV8, hU9, hV9]
  ring

lemma form52 (a b c d e ua ub uc ud ue va vb vc vd ve : ℂ) :
    twoForm slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) (0, ![-va, -vb, vd, -vc, -ve]) =
      (1 / 2) * (-b^2*c^2*d^2*ua*ve + b^2*c^2*d^2*ue*va + 2*b^2*c*d*ua*ve - 2*b^2*c*d*ue*va + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ua*ve - b^2*ud*va + b^2*ue*va + 2*b*c^2*d*ua*ve - 2*b*c^2*d*ue*va - 2*b*c*ua*ve + 2*b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va + c^2*d^2*ub*ve - c^2*d^2*ue*vb - c^2*ua*ve + c^2*ud*ve + c^2*ue*va - c^2*ue*vd - 2*c*d*ub*ve + 2*c*d*ue*vb - d^2*ub*vc + d^2*uc*vb + ua*vb + ua*vc - ub*va - ub*vd + ub*ve - uc*va + uc*vd + uc*ve + ud*vb - ud*vc - ue*vb - ue*vc) := by
  have hU0 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 0 0 1 = 0 := congrFun₂ (R52_0 a b c d e ua ub uc ud ue) 0 1
  have hV0 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 0 0 1 = 0 := congrFun₂ (R52_0 a b c d e va vb vc vd ve) 0 1
  have hU1 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 1 1 0 = -ua := congrFun₂ (R52_1 a b c d e ua ub uc ud ue) 1 0
  have hV1 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 1 1 0 = -va := congrFun₂ (R52_1 a b c d e va vb vc vd ve) 1 0
  have hU2 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 2 0 1 = b^2*ua - ub := congrFun₂ (R52_2 a b c d e ua ub uc ud ue) 0 1
  have hV2 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 2 0 1 = b^2*va - vb := congrFun₂ (R52_2 a b c d e va vb vc vd ve) 0 1
  have hU3 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 3 1 0 = -b^2*d^2*ua + 2*b*d*ua + d^2*ub - ua + ud := congrFun₂ (R52_3 a b c d e ua ub uc ud ue) 1 0
  have hV3 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 3 1 0 = -b^2*d^2*va + 2*b*d*va + d^2*vb - va + vd := congrFun₂ (R52_3 a b c d e va vb vc vd ve) 1 0
  have hU4 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 4 0 1 = b^2*c^2*d^2*ua - 2*b^2*c*d*ua + b^2*ua - 2*b*c^2*d*ua + 2*b*c*ua - c^2*d^2*ub + c^2*ua - c^2*ud + 2*c*d*ub - ub - uc := congrFun₂ (R52_4 a b c d e ua ub uc ud ue) 0 1
  have hV4 : Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 4 0 1 = b^2*c^2*d^2*va - 2*b^2*c*d*va + b^2*va - 2*b*c^2*d*va + 2*b*c*va - c^2*d^2*vb + c^2*va - c^2*vd + 2*c*d*vb - vb - vc := congrFun₂ (R52_4 a b c d e va vb vc vd ve) 0 1
  rw [twoForm_eq _ _ _ _ (by decide), Fin.sum_univ_five]
  change (1 / 2) * (((-va) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 0 0 1 - (-ua) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 0 0 1) + ((-vb) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 1 1 0 - (-ub) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 1 1 0) + ((vd) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 2 0 1 - (ud) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 2 0 1) + ((-vc) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 3 1 0 - (-uc) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 3 1 0) + ((-ve) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue]) 4 0 1 - (-ue) * Rlog slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-va, -vb, vd, -vc, -ve]) 4 0 1)) = _
  rw [hU0, hV0, hU1, hV1, hU2, hV2, hU3, hV3, hU4, hV4]
  ring

set_option maxHeartbeats 1600000 in
/-- both forms in the chart `c ≠ 0` -/
lemma chart_one (a b c d e ua ub uc ud ue va vb vc vd ve : ℂ) (hc : c = 1 + a * b) (hd : d = 1 - a * e)
    (he : e = b * d - 1) (huc : uc = a * ub + ua * b) (hud : ud = -(a * ue + ua * e)) (hue : ue = b * ud + ub * d)
    (hvc : vc = a * vb + va * b) (hvd : vd = -(a * ve + va * e)) (hve : ve = b * vd + vb * d) (h0 : c ≠ 0) :
    a^2*b*e^2*ua*vc - a^2*b*e^2*uc*va - a^2*b*e*ua*vb + a^2*b*e*ub*va - a^2*b*e*uc*vd + a^2*b*e*ud*vc + a^2*b*ub*vd - a^2*b*ud*vb + a^2*e*uc*ve - a^2*e*ue*vc - a^2*ub*ve + a^2*ue*vb + a*b^2*d*e*ua*vc - a*b^2*d*e*uc*va - a*b^2*d*ua*vb + a*b^2*d*ub*va + a*b^2*ua*ve - a*b^2*ue*va - a*b*c*d*e^2*ua*vc + a*b*c*d*e^2*uc*va + a*b*c*d*e*ua*vb - a*b*c*d*e*ub*va + a*b*c*d*e*uc*vd - a*b*c*d*e*ud*vc - a*b*c*d*ub*vd + a*b*c*d*ud*vb - a*b*c*e*ua*ve + a*b*c*e*ue*va - a*b*c*ud*ve + a*b*c*ue*vd + a*b*d*e*ua*vc - a*b*d*e*uc*va - a*b*d*uc*vd + a*b*d*ud*vc - a*b*e*ua*vc + a*b*e*uc*va + a*b*ua*vb - a*b*ub*va - a*c*d*e*uc*ve + a*c*d*e*ue*vc + a*c*d*ub*ve - a*c*d*ue*vb - a*c*e^2*ua*vc + a*c*e^2*uc*va + a*c*e*ua*vb - a*c*e*ub*va + a*c*e*uc*vd - a*c*e*ud*vc - a*c*ub*vd + a*c*ud*vb - a*d*e*ub*vc + a*d*e*uc*vb + a*d*uc*ve - a*d*ue*vc - a*e*ua*vc + a*e*uc*va - a*ub*ve + a*uc*vd - a*ud*vc + a*ue*vb + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ud*va - b*c*d^2*e*ua*vc + b*c*d^2*e*uc*va + b*c*d^2*uc*vd - b*c*d^2*ud*vc - b*c*d*e*ua*vc + b*c*d*e*uc*va + b*c*d*ua*vb - b*c*d*ub*va - b*c*e*ua*vd + b*c*e*ud*va - b*c*ua*ve + b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va - b*ua*vd + b*ud*va + c^2*d*e^2*ua*vc - c^2*d*e^2*uc*va - c^2*d*e*ua*vb + c^2*d*e*ub*va - c^2*d*e*uc*vd + c^2*d*e*ud*vc + c^2*d*ub*vd - c^2*d*ud*vb + c^2*e*ua*ve - c^2*e*ue*va + c^2*ud*ve - c^2*ue*vd - c*d^2*uc*ve + c*d^2*ue*vc + c*d*e*ua*vc - c*d*e*uc*va - c*d*uc*vd + c*d*ud*vc + c*e*ua*vc - c*e*uc*va - c*ua*vb + c*ub*va - c*ud*ve + c*ue*vd - d^2*ub*vc + d^2*uc*vb + d*ub*vc - d*uc*vb - 2*e*ua*vc + 2*e*uc*va + 2*ua*vb + ua*vc + ua*ve - 2*ub*va - ub*vd - uc*va + 2*uc*vd + uc*ve + ud*vb - 2*ud*vc - ue*va - ue*vc = 2 * (ua * vb - ub * va) / c ∧
    -b^2*c^2*d^2*ua*ve + b^2*c^2*d^2*ue*va + 2*b^2*c*d*ua*ve - 2*b^2*c*d*ue*va + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ua*ve - b^2*ud*va + b^2*ue*va + 2*b*c^2*d*ua*ve - 2*b*c^2*d*ue*va - 2*b*c*ua*ve + 2*b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va + c^2*d^2*ub*ve - c^2*d^2*ue*vb - c^2*ua*ve + c^2*ud*ve + c^2*ue*va - c^2*ue*vd - 2*c*d*ub*ve + 2*c*d*ue*vb - d^2*ub*vc + d^2*uc*vb + ua*vb + ua*vc - ub*va - ub*vd + ub*ve - uc*va + uc*vd + uc*ve + ud*vb - ud*vc - ue*vb - ue*vc = 2 * (ua * vb - ub * va) / c := by
  have r1 : d * (1 + a * b) = 1 + a := by linear_combination hd + (-a) * he
  have r2 : ud * (1 + a * b) = ua - d * uc := by linear_combination hud + (-a) * hue - ua * he + d * huc
  have r3 : vd * (1 + a * b) = va - d * vc := by linear_combination hvd + (-a) * hve - va * he + d * hvc
  subst hue hve he huc hvc hc
  rw [eq_div_iff h0, eq_div_iff h0]
  constructor
  · linear_combination (-a^3*b^3*d*ub*vd + a^3*b^3*d*ud*vb + a^3*b^2*ub*vd - a^3*b^2*ud*vb - a^2*b^4*d*ua*vd + a^2*b^4*d*ud*va - a^2*b^3*d^2*ua*vb + a^2*b^3*d^2*ub*va + a^2*b^3*ua*vd - a^2*b^3*ud*va + a^2*b^2*d*ua*vb - a^2*b^2*d*ub*va - 2*a^2*b^2*d*ub*vd + 2*a^2*b^2*d*ud*vb + a^2*b*ub*vd - a^2*b*ud*vb - 2*a*b^3*d*ua*vd + 2*a*b^3*d*ud*va - a*b^3*ua*vd + a*b^3*ud*va - 2*a*b^2*d^2*ua*vb + 2*a*b^2*d^2*ub*va + a*b^2*ua*vd - a*b^2*ud*va + a*b*d*ua*vb - a*b*d*ub*va - a*b*d*ub*vd + a*b*d*ud*vb - a*b*ua*vb + a*b*ub*va + a*b*ub*vd - a*b*ud*vb - b^2*d*ua*vd + b^2*d*ud*va - b^2*ua*vd + b^2*ud*va - b*d^2*ua*vb + b*d^2*ub*va + ua*vb - ub*va + ub*vd - ud*vb) * r1 + (-2*a*vb - 2*b*va) * r2 + (2*a*ub + 2*b*ua) * r3
  · linear_combination (-a^2*b^5*d*ua*vd + a^2*b^5*d*ud*va - a^2*b^4*d^2*ua*vb + a^2*b^4*d^2*ub*va + a^2*b^4*ua*vd - a^2*b^4*ud*va + a^2*b^3*d*ua*vb - a^2*b^3*d*ub*va + a^2*b^3*d*ub*vd - a^2*b^3*d*ud*vb - 2*a*b^4*d*ua*vd + 2*a*b^4*d*ud*va + a*b^4*ua*vd - a*b^4*ud*va - 2*a*b^3*d^2*ua*vb + 2*a*b^3*d^2*ub*va + a*b^3*d*ua*vb - a*b^3*d*ub*va + 3*a*b^3*ua*vd - 3*a*b^3*ud*va + 4*a*b^2*d*ua*vb - 4*a*b^2*d*ub*va + 2*a*b^2*d*ub*vd - 2*a*b^2*d*ud*vb - a*b^2*ub*vd + a*b^2*ud*vb - a*b*ua*vb + a*b*ub*va - a*b*ub*vd + a*b*ud*vb - b^3*d*ua*vd + b^3*d*ud*va + b^3*ua*vd - b^3*ud*va - b^2*d^2*ua*vb + b^2*d^2*ub*va + b^2*d*ua*vb - b^2*d*ub*va + 2*b^2*ua*vd - 2*b^2*ud*va + 3*b*d*ua*vb - 3*b*d*ub*va + b*d*ub*vd - b*d*ud*vb - b*ub*vd + b*ud*vb - ua*vb + ub*va - ub*vd + ud*vb) * r1 + (-2*b^2*va + 2*vb) * r2 + (2*b^2*ua - 2*ub) * r3

/-- both forms in the chart `c = 0` -/
lemma chart_two (a b c d e ua ub uc ud ue va vb vc vd ve : ℂ) (hc : c = 1 + a * b) (hd : d = 1 - a * e)
    (he : e = b * d - 1) (huc : uc = a * ub + ua * b) (hud : ud = -(a * ue + ua * e)) (hue : ue = b * ud + ub * d)
    (hvc : vc = a * vb + va * b) (hvd : vd = -(a * ve + va * e)) (hve : ve = b * vd + vb * d) (h0 : c = 0) :
    a^2*b*e^2*ua*vc - a^2*b*e^2*uc*va - a^2*b*e*ua*vb + a^2*b*e*ub*va - a^2*b*e*uc*vd + a^2*b*e*ud*vc + a^2*b*ub*vd - a^2*b*ud*vb + a^2*e*uc*ve - a^2*e*ue*vc - a^2*ub*ve + a^2*ue*vb + a*b^2*d*e*ua*vc - a*b^2*d*e*uc*va - a*b^2*d*ua*vb + a*b^2*d*ub*va + a*b^2*ua*ve - a*b^2*ue*va - a*b*c*d*e^2*ua*vc + a*b*c*d*e^2*uc*va + a*b*c*d*e*ua*vb - a*b*c*d*e*ub*va + a*b*c*d*e*uc*vd - a*b*c*d*e*ud*vc - a*b*c*d*ub*vd + a*b*c*d*ud*vb - a*b*c*e*ua*ve + a*b*c*e*ue*va - a*b*c*ud*ve + a*b*c*ue*vd + a*b*d*e*ua*vc - a*b*d*e*uc*va - a*b*d*uc*vd + a*b*d*ud*vc - a*b*e*ua*vc + a*b*e*uc*va + a*b*ua*vb - a*b*ub*va - a*c*d*e*uc*ve + a*c*d*e*ue*vc + a*c*d*ub*ve - a*c*d*ue*vb - a*c*e^2*ua*vc + a*c*e^2*uc*va + a*c*e*ua*vb - a*c*e*ub*va + a*c*e*uc*vd - a*c*e*ud*vc - a*c*ub*vd + a*c*ud*vb - a*d*e*ub*vc + a*d*e*uc*vb + a*d*uc*ve - a*d*ue*vc - a*e*ua*vc + a*e*uc*va - a*ub*ve + a*uc*vd - a*ud*vc + a*ue*vb + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ud*va - b*c*d^2*e*ua*vc + b*c*d^2*e*uc*va + b*c*d^2*uc*vd - b*c*d^2*ud*vc - b*c*d*e*ua*vc + b*c*d*e*uc*va + b*c*d*ua*vb - b*c*d*ub*va - b*c*e*ua*vd + b*c*e*ud*va - b*c*ua*ve + b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va - b*ua*vd + b*ud*va + c^2*d*e^2*ua*vc - c^2*d*e^2*uc*va - c^2*d*e*ua*vb + c^2*d*e*ub*va - c^2*d*e*uc*vd + c^2*d*e*ud*vc + c^2*d*ub*vd - c^2*d*ud*vb + c^2*e*ua*ve - c^2*e*ue*va + c^2*ud*ve - c^2*ue*vd - c*d^2*uc*ve + c*d^2*ue*vc + c*d*e*ua*vc - c*d*e*uc*va - c*d*uc*vd + c*d*ud*vc + c*e*ua*vc - c*e*uc*va - c*ua*vb + c*ub*va - c*ud*ve + c*ue*vd - d^2*ub*vc + d^2*uc*vb + d*ub*vc - d*uc*vb - 2*e*ua*vc + 2*e*uc*va + 2*ua*vb + ua*vc + ua*ve - 2*ub*va - ub*vd - uc*va + 2*uc*vd + uc*ve + ud*vb - 2*ud*vc - ue*va - ue*vc = 2 * (uc * vd - ud * vc) ∧
    -b^2*c^2*d^2*ua*ve + b^2*c^2*d^2*ue*va + 2*b^2*c*d*ua*ve - 2*b^2*c*d*ue*va + b^2*d^2*ua*vc - b^2*d^2*uc*va + b^2*ua*vd - b^2*ua*ve - b^2*ud*va + b^2*ue*va + 2*b*c^2*d*ua*ve - 2*b*c^2*d*ue*va - 2*b*c*ua*ve + 2*b*c*ue*va - 2*b*d*ua*vc + 2*b*d*uc*va + c^2*d^2*ub*ve - c^2*d^2*ue*vb - c^2*ua*ve + c^2*ud*ve + c^2*ue*va - c^2*ue*vd - 2*c*d*ub*ve + 2*c*d*ue*vb - d^2*ub*vc + d^2*uc*vb + ua*vb + ua*vc - ub*va - ub*vd + ub*ve - uc*va + uc*vd + uc*ve + ud*vb - ud*vc - ue*vb - ue*vc = 2 * (uc * vd - ud * vc) := by
  have ha : a = -1 := by linear_combination d * (h0 - hc) - hd + a * he
  subst ha
  have hb : b = 1 := by linear_combination hc - h0
  subst hb
  have hua : ua = d * uc := by linear_combination (-1) * hud + (-1) * hue + d * huc * (-1) + ua * he * 1
  have hub : ub = e * uc := by linear_combination huc + hua - uc * he
  have hva : va = d * vc := by linear_combination (-1) * hvd + (-1) * hve + d * hvc * (-1) + va * he * 1
  have hvb : vb = e * vc := by linear_combination hvc + hva - vc * he
  clear huc hvc hud hvd hd hc
  subst hue hve hub hvb hua hva he h0
  constructor <;> ring


lemma S53 {R : Type} [CommRing R] (s : Fin 10 → R) :
    stokesMatrix slopeFiveThirds s 0 = !![1, 0, 0; 0, 1, 0; s 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 1 = !![1, 0, 0; 0, 1, 0; 0, s 1, 1] ∧
    stokesMatrix slopeFiveThirds s 2 = !![1, s 2, 0; 0, 1, 0; 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 3 = !![1, 0, s 3; 0, 1, 0; 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 4 = !![1, 0, 0; 0, 1, s 4; 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 5 = !![1, 0, 0; s 5, 1, 0; 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 6 = !![1, 0, 0; 0, 1, 0; s 6, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 7 = !![1, 0, 0; 0, 1, 0; 0, s 7, 1] ∧
    stokesMatrix slopeFiveThirds s 8 = !![1, s 8, 0; 0, 1, 0; 0, 0, 1] ∧
    stokesMatrix slopeFiveThirds s 9 = !![1, 0, s 9; 0, 1, 0; 0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [stokesMatrix, slopeFiveThirds, Matrix.single_apply, Matrix.one_apply])

lemma S52 {R : Type} [CommRing R] (s : Fin 5 → R) :
    stokesMatrix slopeFiveHalves s 0 = !![1, 0; s 0, 1] ∧
    stokesMatrix slopeFiveHalves s 1 = !![1, s 1; 0, 1] ∧
    stokesMatrix slopeFiveHalves s 2 = !![1, 0; s 2, 1] ∧
    stokesMatrix slopeFiveHalves s 3 = !![1, s 3; 0, 1] ∧
    stokesMatrix slopeFiveHalves s 4 = !![1, 0; s 4, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [stokesMatrix, slopeFiveHalves, Matrix.single_apply, Matrix.one_apply])

/-- first half of the product, second half, and the inverse of the second half -/
lemma prod53 {R : Type} [CommRing R] (s : Fin 10 → R) : ∃ B : Matrix (Fin 3) (Fin 3) R,
    partialProduct slopeFiveThirds s 10 =
      B * !![1 + s 0 * s 3, s 1 * s 3 + s 2, s 3;
             s 0 * s 4, s 1 * s 4 + 1, s 4; s 0, s 1, 1] ∧
    !![1, -s 8, -s 9; -s 5, s 5 * s 8 + 1, s 5 * s 9; -s 6, s 6 * s 8 - s 7, s 6 * s 9 + 1] * B = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S53 s
  refine ⟨stokesMatrix slopeFiveThirds s 9 * (stokesMatrix slopeFiveThirds s 8 * (stokesMatrix slopeFiveThirds s 7 *
    (stokesMatrix slopeFiveThirds s 6 * stokesMatrix slopeFiveThirds s 5))), ?_, ?_⟩
  · have e : partialProduct slopeFiveThirds s 10 =
      stokesMatrix slopeFiveThirds s 9 * (stokesMatrix slopeFiveThirds s 8 * (stokesMatrix slopeFiveThirds s 7 *
      (stokesMatrix slopeFiveThirds s 6 * (stokesMatrix slopeFiveThirds s 5 * (stokesMatrix slopeFiveThirds s 4 *
      (stokesMatrix slopeFiveThirds s 3 * (stokesMatrix slopeFiveThirds s 2 * (stokesMatrix slopeFiveThirds s 1 *
      (stokesMatrix slopeFiveThirds s 0 * 1))))))))) := rfl
    have e' : stokesMatrix slopeFiveThirds s 4 *
      (stokesMatrix slopeFiveThirds s 3 * (stokesMatrix slopeFiveThirds s 2 * (stokesMatrix slopeFiveThirds s 1 *
      (stokesMatrix slopeFiveThirds s 0 * 1)))) = !![1 + s 0 * s 3, s 1 * s 3 + s 2, s 3;
             s 0 * s 4, s 1 * s 4 + 1, s 4; s 0, s 1, 1] := by
      rw [h0, h1, h2, h3, h4, mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    rw [e, e']
    simp only [Matrix.mul_assoc]
  · rw [h5, h6, h7, h8, h9]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

lemma prod52 {R : Type} [CommRing R] (t : Fin 5 → R) : ∃ B : Matrix (Fin 2) (Fin 2) R,
    partialProduct slopeFiveHalves t 5 = B * !![1 + t 0 * t 1, t 1; t 0, 1] ∧
    !![t 3 * t 4 + 1, -t 3; -t 2 * t 3 * t 4 - t 2 - t 4, t 2 * t 3 + 1] * B = 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := S52 t
  refine ⟨stokesMatrix slopeFiveHalves t 4 * (stokesMatrix slopeFiveHalves t 3 * stokesMatrix slopeFiveHalves t 2),
    ?_, ?_⟩
  · have e : partialProduct slopeFiveHalves t 5 =
      stokesMatrix slopeFiveHalves t 4 * (stokesMatrix slopeFiveHalves t 3 * (stokesMatrix slopeFiveHalves t 2 *
      (stokesMatrix slopeFiveHalves t 1 * (stokesMatrix slopeFiveHalves t 0 * 1)))) := rfl
    have e' : stokesMatrix slopeFiveHalves t 1 * (stokesMatrix slopeFiveHalves t 0 * 1) =
        !![1 + t 0 * t 1, t 1; t 0, 1] := by
      rw [h0, h1, mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    rw [e, e']
    simp only [Matrix.mul_assoc]
  · rw [h2, h3, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

lemma cyc {n : ℕ} {R : Type} [CommRing R] {H A B Bi : Matrix (Fin n) (Fin n) R} (hB : Bi * B = 1) :
    H * (B * A) = 1 ↔ A * H = Bi := by
  constructor
  · intro h
    have h2 : (B * A) * H = 1 := mul_eq_one_comm.mp h
    calc A * H = (Bi * B) * (A * H) := by rw [hB, one_mul]
      _ = Bi * ((B * A) * H) := by simp only [Matrix.mul_assoc]
      _ = Bi := by rw [h2, mul_one]
  · intro h
    have h2 : (B * A) * H = 1 := by rw [Matrix.mul_assoc, h]; exact mul_eq_one_comm.mp hB
    exact mul_eq_one_comm.mp h2

/-- the equations of `E_Θ` for `<z^(5/3)>`, solved -/
lemma mem53 {R : Type} [CommRing R] (p : R × (Fin 10 → R)) : p ∈ RepVariety slopeFiveThirds R ↔
    p.1 = 1 ∧ p.2 0 = -p.2 5 ∧ p.2 1 = -p.2 6 ∧ p.2 2 = -p.2 7 ∧ p.2 3 = -p.2 8 ∧ p.2 9 = -p.2 4 ∧
    p.2 4 = 1 + p.2 5 * p.2 8 ∧ p.2 6 = 1 - p.2 5 * p.2 7 ∧ p.2 7 = p.2 8 * p.2 6 - 1 := by
  obtain ⟨τ, s⟩ := p
  obtain ⟨B, hP, hB⟩ := prod53 s
  have key : (slopeFiveThirds.formal τ * partialProduct slopeFiveThirds s 10 = 1) ↔
      !![s 1 * s 3 + s 2, s 3, τ * (1 + s 0 * s 3); s 1 * s 4 + 1, s 4, τ * (s 0 * s 4); s 1, 1, τ * s 0] =
      !![1, -s 8, -s 9; -s 5, s 5 * s 8 + 1, s 5 * s 9; -s 6, s 6 * s 8 - s 7, s 6 * s 9 + 1] := by
    rw [hP, cyc hB]
    have : !![1 + s 0 * s 3, s 1 * s 3 + s 2, s 3;
             s 0 * s 4, s 1 * s 4 + 1, s 4; s 0, s 1, 1] * slopeFiveThirds.formal τ =
        !![s 1 * s 3 + s 2, s 3, τ * (1 + s 0 * s 3); s 1 * s 4 + 1, s 4, τ * (s 0 * s 4); s 1, 1, τ * s 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slopeFiveThirds, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    rw [this]
  change (IsUnit τ ∧ slopeFiveThirds.formal τ * partialProduct slopeFiveThirds s 10 = 1) ↔ _
  rw [key]
  dsimp only
  constructor
  · rintro ⟨-, h⟩
    have hdet : (s 1 * s 3 + s 2) * s 4 * (τ * s 0) - (s 1 * s 3 + s 2) * (τ * (s 0 * s 4)) * 1
        - s 3 * (s 1 * s 4 + 1) * (τ * s 0) + s 3 * (τ * (s 0 * s 4)) * s 1
        + (τ * (1 + s 0 * s 3)) * (s 1 * s 4 + 1) * 1 - (τ * (1 + s 0 * s 3)) * s 4 * s 1 =
        1 * (s 5 * s 8 + 1) * (s 6 * s 9 + 1) - 1 * (s 5 * s 9) * (s 6 * s 8 - s 7)
        - (-s 8) * (-s 5) * (s 6 * s 9 + 1) + (-s 8) * (s 5 * s 9) * (-s 6)
        + (-s 9) * (-s 5) * (s 6 * s 8 - s 7) - (-s 9) * (s 5 * s 8 + 1) * (-s 6) := by
      have := congrArg Matrix.det h
      rw [Matrix.det_fin_three, Matrix.det_fin_three] at this
      exact this
    have hτ : τ = 1 := by linear_combination hdet
    subst hτ
    have e00 : s 1 * s 3 + s 2 = 1 := congrFun₂ h 0 0
    have e01 : s 3 = -s 8 := congrFun₂ h 0 1
    have e02 : 1 * (1 + s 0 * s 3) = -s 9 := congrFun₂ h 0 2
    have e10 : s 1 * s 4 + 1 = -s 5 := congrFun₂ h 1 0
    have e11 : s 4 = s 5 * s 8 + 1 := congrFun₂ h 1 1
    have e12 : 1 * (s 0 * s 4) = s 5 * s 9 := congrFun₂ h 1 2
    have e20 : s 1 = -s 6 := congrFun₂ h 2 0
    have e21 : 1 = s 6 * s 8 - s 7 := congrFun₂ h 2 1
    have e22 : 1 * s 0 = s 6 * s 9 + 1 := congrFun₂ h 2 2
    have y : s 9 + s 4 = s 8 * (s 0 + s 5) := by linear_combination e02 + e11 - s 0 * e01
    have x : s 0 + s 5 = 0 := by linear_combination e12 - (s 0 + s 5) * e11 + s 5 * y
    refine ⟨rfl, by linear_combination x, e20, ?_, e01, by linear_combination y + s 8 * x,
      by linear_combination e11, ?_, by linear_combination e21⟩
    · linear_combination e00 + e21 - s 3 * e20 + s 6 * e01
    · linear_combination s 5 * e21 - s 6 * e11 - e10 + s 4 * e20
  · rintro ⟨rfl, h0, h1, h2, h3, h9, h4, h6, h7⟩
    refine ⟨isUnit_one, ?_⟩
    have hcd : s 4 * s 6 = 1 + s 5 := by linear_combination s 6 * h4 + h6 - s 5 * h7
    ext i j
    fin_cases i <;> fin_cases j
    · change s 1 * s 3 + s 2 = 1
      rw [h1, h2, h3]; linear_combination (-1) * h7
    · exact h3
    · change 1 * (1 + s 0 * s 3) = -s 9
      rw [h0, h3, h9]; linear_combination (-1) * h4
    · change s 1 * s 4 + 1 = -s 5
      rw [h1]; linear_combination (-1) * hcd
    · change s 4 = s 5 * s 8 + 1
      linear_combination h4
    · change 1 * (s 0 * s 4) = s 5 * s 9
      rw [h0, h9]; ring
    · exact h1
    · change 1 = s 6 * s 8 - s 7
      linear_combination h7
    · change 1 * s 0 = s 6 * s 9 + 1
      rw [h0, h9]; linear_combination hcd

/-- the equations of `E_Θ^` for `<w^(5/2)>`, solved -/
lemma mem52 {R : Type} [CommRing R] (p : R × (Fin 5 → R)) : p ∈ RepVariety slopeFiveHalves R ↔
    p.1 = 1 ∧ -p.2 3 = 1 + (-p.2 0) * (-p.2 1) ∧ p.2 2 = 1 - (-p.2 0) * (-p.2 4) ∧
    -p.2 4 = (-p.2 1) * p.2 2 - 1 := by
  obtain ⟨τ, t⟩ := p
  obtain ⟨B, hP, hB⟩ := prod52 t
  have key : (slopeFiveHalves.formal τ * partialProduct slopeFiveHalves t 5 = 1) ↔
      !![-t 1, τ * (1 + t 0 * t 1); -1, τ * t 0] =
      !![t 3 * t 4 + 1, -t 3; -t 2 * t 3 * t 4 - t 2 - t 4, t 2 * t 3 + 1] := by
    rw [hP, cyc hB]
    have : !![1 + t 0 * t 1, t 1; t 0, 1] * slopeFiveHalves.formal τ =
        !![-t 1, τ * (1 + t 0 * t 1); -1, τ * t 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slopeFiveHalves, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    rw [this]
  change (IsUnit τ ∧ slopeFiveHalves.formal τ * partialProduct slopeFiveHalves t 5 = 1) ↔ _
  rw [key]
  dsimp only
  constructor
  · rintro ⟨-, h⟩
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of] at hdet
    have hτ : τ = 1 := by linear_combination hdet
    subst hτ
    have e00 : -t 1 = t 3 * t 4 + 1 := congrFun₂ h 0 0
    have e01 : 1 * (1 + t 0 * t 1) = -t 3 := congrFun₂ h 0 1
    have e10 : -1 = -t 2 * t 3 * t 4 - t 2 - t 4 := congrFun₂ h 1 0
    have e11 : 1 * t 0 = t 2 * t 3 + 1 := congrFun₂ h 1 1
    refine ⟨rfl, by linear_combination (-1) * e01, ?_, ?_⟩
    · linear_combination e10 + t 4 * e11
    · linear_combination (-t 2) * e00 + (-1) * e10
  · rintro ⟨rfl, hc, hd, he⟩
    refine ⟨isUnit_one, ?_⟩
    have hb : -t 1 = t 3 * t 4 + 1 := by
      linear_combination t 4 * hc + (-1) * he + t 1 * hd
    have ha : t 0 = t 2 * t 3 + 1 := by
      linear_combination t 2 * hc + hd + t 0 * he
    ext i j
    fin_cases i <;> fin_cases j
    · exact hb
    · change 1 * (1 + t 0 * t 1) = -t 3
      linear_combination (-1) * hc
    · change -1 = -t 2 * t 3 * t 4 - t 2 - t 4
      linear_combination hd - t 4 * ha
    · change 1 * t 0 = t 2 * t 3 + 1
      linear_combination ha

lemma bijOn_fourier (R : Type) [CommRing R] :
    Set.BijOn (fourierMap (R := R)) (RepVariety slopeFiveThirds R) (RepVariety slopeFiveHalves R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [mem53] at hp
    obtain ⟨hτ, h0, h1, h2, h3, h9, h4, h6, h7⟩ := hp
    rw [mem52]
    change p.1 = 1 ∧ - -p.2 4 = 1 + (- -p.2 5) * (- -p.2 8) ∧ p.2 6 = 1 - (- -p.2 5) * (- -p.2 7) ∧
      - -p.2 7 = (- -p.2 8) * p.2 6 - 1
    simp only [neg_neg]
    exact ⟨hτ, h4, h6, h7⟩
  · intro p hp q hq h
    rw [mem53] at hp hq
    obtain ⟨hτ, h0, h1, h2, h3, h9, -⟩ := hp
    obtain ⟨hτ', h0', h1', h2', h3', h9', -⟩ := hq
    have hv := (Prod.ext_iff.mp h).2
    have k5 : p.2 5 = q.2 5 := neg_injective (congrFun hv 0)
    have k8 : p.2 8 = q.2 8 := neg_injective (congrFun hv 1)
    have k6 : p.2 6 = q.2 6 := congrFun hv 2
    have k4 : p.2 4 = q.2 4 := neg_injective (congrFun hv 3)
    have k7 : p.2 7 = q.2 7 := neg_injective (congrFun hv 4)
    refine Prod.ext (hτ.trans hτ'.symm) (funext fun i => ?_)
    fin_cases i
    · change p.2 0 = q.2 0; rw [h0, h0', k5]
    · change p.2 1 = q.2 1; rw [h1, h1', k6]
    · change p.2 2 = q.2 2; rw [h2, h2', k7]
    · change p.2 3 = q.2 3; rw [h3, h3', k8]
    · exact k4
    · exact k5
    · exact k6
    · exact k7
    · exact k8
    · change p.2 9 = q.2 9; rw [h9, h9', k4]
  · intro t ht
    rw [mem52] at ht
    obtain ⟨hτ, hc, hd, he⟩ := ht
    refine ⟨(t.1, ![t.2 0, -t.2 2, t.2 4, t.2 1, -t.2 3, -t.2 0, t.2 2, -t.2 4, -t.2 1, t.2 3]), ?_, ?_⟩
    · rw [mem53]
      change t.1 = 1 ∧ t.2 0 = - -t.2 0 ∧ -t.2 2 = -t.2 2 ∧ t.2 4 = - -t.2 4 ∧ t.2 1 = - -t.2 1 ∧
        t.2 3 = - -t.2 3 ∧ -t.2 3 = 1 + (-t.2 0) * (-t.2 1) ∧ t.2 2 = 1 - (-t.2 0) * (-t.2 4) ∧
        -t.2 4 = (-t.2 1) * t.2 2 - 1
      exact ⟨hτ, (neg_neg _).symm, rfl, (neg_neg _).symm, (neg_neg _).symm, (neg_neg _).symm, hc, hd, he⟩
    · refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i
      · exact neg_neg (t.2 0)
      · exact neg_neg (t.2 1)
      · rfl
      · exact neg_neg (t.2 3)
      · exact neg_neg (t.2 4)

lemma inf_fst {m : ℕ} (p u : ℂ × (Fin m → ℂ)) (i : Fin m) :
    TrivSqZeroExt.fst ((infinitesimal p u).2 i) = p.2 i := by simp [infinitesimal]
lemma inf_snd {m : ℕ} (p u : ℂ × (Fin m → ℂ)) (i : Fin m) :
    TrivSqZeroExt.snd ((infinitesimal p u).2 i) = u.2 i := by simp [infinitesimal]
lemma inf_fst1 {m : ℕ} (p u : ℂ × (Fin m → ℂ)) : TrivSqZeroExt.fst (infinitesimal p u).1 = p.1 := by
  simp [infinitesimal]
lemma inf_snd1 {m : ℕ} (p u : ℂ × (Fin m → ℂ)) : TrivSqZeroExt.snd (infinitesimal p u).1 = u.1 := by
  simp [infinitesimal]

lemma tangent53 (p u : ℂ × (Fin 10 → ℂ)) (hp : p ∈ RepVariety slopeFiveThirds ℂ) :
    u ∈ TangentVectors slopeFiveThirds p ↔
    u.1 = 0 ∧ u.2 0 = -u.2 5 ∧ u.2 1 = -u.2 6 ∧ u.2 2 = -u.2 7 ∧ u.2 3 = -u.2 8 ∧ u.2 9 = -u.2 4 ∧
    u.2 4 = p.2 5 * u.2 8 + u.2 5 * p.2 8 ∧ u.2 6 = -(p.2 5 * u.2 7 + u.2 5 * p.2 7) ∧
    u.2 7 = p.2 8 * u.2 6 + u.2 8 * p.2 6 := by
  rw [mem53] at hp
  obtain ⟨g, g0, g1, g2, g3, g9, g4, g6, g7⟩ := hp
  change infinitesimal p u ∈ RepVariety slopeFiveThirds (DualNumber ℂ) ↔ _
  rw [mem53]
  simp only [TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, inf_fst, inf_snd, inf_fst1, inf_snd1,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, zero_sub, sub_zero]
  constructor
  · rintro ⟨⟨-, h⟩, ⟨-, h0⟩, ⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h9⟩, ⟨-, h4⟩, ⟨-, h6⟩, ⟨-, h7⟩⟩
    exact ⟨h, h0, h1, h2, h3, h9, h4, h6, h7⟩
  · rintro ⟨h, h0, h1, h2, h3, h9, h4, h6, h7⟩
    exact ⟨⟨g, h⟩, ⟨g0, h0⟩, ⟨g1, h1⟩, ⟨g2, h2⟩, ⟨g3, h3⟩, ⟨g9, h9⟩, ⟨g4, h4⟩, ⟨g6, h6⟩, ⟨g7, h7⟩⟩

lemma inf_fourier (p u : ℂ × (Fin 10 → ℂ)) :
    infinitesimal (fourierMap p) (fourierMap u) = fourierMap (infinitesimal p u) := by
  refine Prod.ext rfl (funext fun i => ?_)
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [inf_fst]
    fin_cases i <;> simp [fourierMap, infinitesimal]
  · rw [inf_snd]
    fin_cases i <;> simp [fourierMap, infinitesimal]

lemma inf_split {m : ℕ} (q : DualNumber ℂ × (Fin m → DualNumber ℂ)) :
    q = infinitesimal (q.1.fst, fun i => (q.2 i).fst) (q.1.snd, fun i => (q.2 i).snd) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [inf_fst1]
    · rw [inf_snd1]
  · refine TrivSqZeroExt.ext ?_ ?_
    · rw [inf_fst]
    · rw [inf_snd]

lemma inf_inj {m : ℕ} {p u p' u' : ℂ × (Fin m → ℂ)} (h : infinitesimal p u = infinitesimal p' u') :
    p = p' ∧ u = u' := by
  constructor
  · refine Prod.ext ?_ (funext fun i => ?_)
    · rw [← inf_fst1 p u, h, inf_fst1]
    · rw [← inf_fst p u, h, inf_fst]
  · refine Prod.ext ?_ (funext fun i => ?_)
    · rw [← inf_snd1 p u, h, inf_snd1]
    · rw [← inf_snd p u, h, inf_snd]

lemma base_mem {q u : ℂ × (Fin 10 → ℂ)}
    (h : infinitesimal q u ∈ RepVariety slopeFiveThirds (DualNumber ℂ)) :
    q ∈ RepVariety slopeFiveThirds ℂ := by
  rw [mem53] at h ⊢
  simp only [TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, inf_fst, inf_fst1] at h
  exact ⟨h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1.1, h.2.2.2.2.2.2.1.1,
    h.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.1⟩

lemma bijOn_tangent (p : ℂ × (Fin 10 → ℂ)) (hp : p ∈ RepVariety slopeFiveThirds ℂ) :
    Set.BijOn fourierMap (TangentVectors slopeFiveThirds p) (TangentVectors slopeFiveHalves (fourierMap p)) := by
  have hD := bijOn_fourier (DualNumber ℂ)
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    change infinitesimal (fourierMap p) (fourierMap u) ∈ RepVariety slopeFiveHalves (DualNumber ℂ)
    rw [inf_fourier]
    exact hD.mapsTo hu
  · intro u hu v hv h
    have h' : fourierMap (infinitesimal p u) = fourierMap (infinitesimal p v) := by
      rw [← inf_fourier, ← inf_fourier, h]
    exact (inf_inj (hD.injOn hu hv h')).2
  · intro w hw
    obtain ⟨q, hq, hqw⟩ := hD.surjOn hw
    rw [inf_split q] at hq hqw
    rw [← inf_fourier] at hqw
    obtain ⟨h1, h2⟩ := inf_inj hqw
    have h3 := (bijOn_fourier ℂ).injOn (base_mem hq) hp h1
    rw [h3] at hq
    exact ⟨_, hq, h2⟩

lemma point53 {p : ℂ × (Fin 10 → ℂ)} (hp : p ∈ RepVariety slopeFiveThirds ℂ) : ∃ a b c d e : ℂ,
    p = (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) ∧ c = 1 + a * b ∧ d = 1 - a * e ∧ e = b * d - 1 := by
  rw [mem53] at hp
  obtain ⟨g, g0, g1, g2, g3, g9, g4, g6, g7⟩ := hp
  refine ⟨p.2 5, p.2 8, p.2 4, p.2 6, p.2 7, Prod.ext g (funext fun i => ?_), g4, g6, g7⟩
  fin_cases i
  exacts [g0, g1, g2, g3, rfl, rfl, rfl, rfl, rfl, g9]

lemma vector53 {a b c d e : ℂ}
    (hp : ((1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) : ℂ × (Fin 10 → ℂ)) ∈ RepVariety slopeFiveThirds ℂ)
    (u : ℂ × (Fin 10 → ℂ)) :
    u ∈ TangentVectors slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c]) ↔ ∃ ua ub uc ud ue : ℂ,
      u = (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) ∧
      uc = a * ub + ua * b ∧ ud = -(a * ue + ua * e) ∧ ue = b * ud + ub * d := by
  rw [tangent53 _ _ hp]
  constructor
  · rintro ⟨g, g0, g1, g2, g3, g9, g4, g6, g7⟩
    refine ⟨u.2 5, u.2 8, u.2 4, u.2 6, u.2 7, Prod.ext g (funext fun i => ?_), g4, g6, g7⟩
    fin_cases i
    exacts [g0, g1, g2, g3, rfl, rfl, rfl, rfl, rfl, g9]
  · rintro ⟨ua, ub, uc, ud, ue, rfl, h1, h2, h3⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩

lemma fourier_expl (x a b c d e : ℂ) :
    fourierMap ((x, ![-a, -d, -e, -b, c, a, d, e, b, -c]) : ℂ × (Fin 10 → ℂ)) = (x, ![-a, -b, d, -c, -e]) := rfl

/-- the value of the two-form of `<z^(5/3)>` and `<w^(5/2)>` in the two charts -/
lemma forms (a b c d e ua ub uc ud ue va vb vc vd ve : ℂ) (hc : c = 1 + a * b) (hd : d = 1 - a * e)
    (he : e = b * d - 1) (huc : uc = a * ub + ua * b) (hud : ud = -(a * ue + ua * e)) (hue : ue = b * ud + ub * d)
    (hvc : vc = a * vb + va * b) (hvd : vd = -(a * ve + va * e)) (hve : ve = b * vd + vb * d) :
    (c ≠ 0 →
      twoForm slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c])
        (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) =
        (ua * vb - ub * va) / c ∧
      twoForm slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue])
        (0, ![-va, -vb, vd, -vc, -ve]) = (ua * vb - ub * va) / c) ∧
    (c = 0 →
      twoForm slopeFiveThirds (1, ![-a, -d, -e, -b, c, a, d, e, b, -c])
        (0, ![-ua, -ud, -ue, -ub, uc, ua, ud, ue, ub, -uc]) (0, ![-va, -vd, -ve, -vb, vc, va, vd, ve, vb, -vc]) =
        uc * vd - ud * vc ∧
      twoForm slopeFiveHalves (1, ![-a, -b, d, -c, -e]) (0, ![-ua, -ub, ud, -uc, -ue])
        (0, ![-va, -vb, vd, -vc, -ve]) = uc * vd - ud * vc) := by
  rw [form53, form52]
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := chart_one a b c d e ua ub uc ud ue va vb vc vd ve hc hd he huc hud hue hvc hvd hve h0
    rw [h1, h2]
    constructor <;> ring
  · intro h0
    obtain ⟨h1, h2⟩ := chart_two a b c d e ua ub uc ud ue va vb vc vd ve hc hd he huc hud hue hvc hvd hve h0
    rw [h1, h2]
    constructor <;> ring

lemma nonempty53 : (RepVariety slopeFiveThirds ℂ).Nonempty := by
  refine ⟨(1, ![0, -1, 0, -1, 1, 0, 1, 0, 1, -1]), ?_⟩
  rw [mem53]
  change (1 : ℂ) = 1 ∧ (0 : ℂ) = -0 ∧ (-1 : ℂ) = -1 ∧ (0 : ℂ) = -0 ∧ (-1 : ℂ) = -1 ∧ (-1 : ℂ) = -1 ∧
    (1 : ℂ) = 1 + 0 * 1 ∧ (1 : ℂ) = 1 - 0 * 0 ∧ (0 : ℂ) = 1 * 1 - 1
  norm_num

lemma moment (p : ℂ × (Fin 10 → ℂ)) :
    momentMap slopeFiveHalves (fourierMap p) = (-1) ^ 5 * momentMap slopeFiveThirds p := by
  have h2 : (slopeFiveHalves.formal p.1 ^ 2) 0 0 = -p.1 := by
    simp [slopeFiveHalves, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  have h3 : (slopeFiveThirds.formal p.1 ^ 3) 0 0 = p.1 := by
    simp [slopeFiveThirds, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  change ((slopeFiveHalves.formal p.1 ^ 2) 0 0)⁻¹ = (-1) ^ 5 * ((slopeFiveThirds.formal p.1 ^ 3) 0 0)⁻¹
  rw [h2, h3, inv_neg]
  ring

theorem final :
    (∀ (R : Type) [CommRing R],
      Set.BijOn (fourierMap (R := R)) (RepVariety slopeFiveThirds R) (RepVariety slopeFiveHalves R)) ∧
    (RepVariety slopeFiveThirds ℂ).Nonempty ∧
    ∀ p ∈ RepVariety slopeFiveThirds ℂ,
      momentMap slopeFiveHalves (fourierMap p) = (-1) ^ 5 * momentMap slopeFiveThirds p ∧
      Set.BijOn fourierMap (TangentVectors slopeFiveThirds p) (TangentVectors slopeFiveHalves (fourierMap p)) ∧
      (∀ u ∈ TangentVectors slopeFiveThirds p, ∀ v ∈ TangentVectors slopeFiveThirds p,
        twoForm slopeFiveHalves (fourierMap p) (fourierMap u) (fourierMap v) =
          twoForm slopeFiveThirds p u v) ∧
      (∀ u ∈ TangentVectors slopeFiveThirds p,
        (∀ v ∈ TangentVectors slopeFiveThirds p, twoForm slopeFiveThirds p u v = 0) → u = 0) := by
  refine ⟨fun R _ => bijOn_fourier R, nonempty53, fun p hp => ⟨moment p, bijOn_tangent p hp, ?_, ?_⟩⟩
  · obtain ⟨a, b, c, d, e, rfl, hc, hd, he⟩ := point53 hp
    intro u hu v hv
    rw [vector53 hp] at hu hv
    obtain ⟨ua, ub, uc, ud, ue, rfl, hu1, hu2, hu3⟩ := hu
    obtain ⟨va, vb, vc, vd, ve, rfl, hv1, hv2, hv3⟩ := hv
    rw [fourier_expl, fourier_expl, fourier_expl]
    obtain ⟨f1, f2⟩ := forms a b c d e ua ub uc ud ue va vb vc vd ve hc hd he hu1 hu2 hu3 hv1 hv2 hv3
    by_cases h0 : c = 0
    · rw [(f2 h0).1, (f2 h0).2]
    · rw [(f1 h0).1, (f1 h0).2]
  · obtain ⟨a, b, c, d, e, rfl, hc, hd, he⟩ := point53 hp
    intro u hu hall
    rw [vector53 hp] at hu
    obtain ⟨ua, ub, uc, ud, ue, rfl, hu1, hu2, hu3⟩ := hu
    have test : ∀ va vb vc vd ve : ℂ, vc = a * vb + va * b → vd = -(a * ve + va * e) → ve = b * vd + vb * d →
        (c ≠ 0 → ua * vb - ub * va = 0) ∧ (c = 0 → uc * vd - ud * vc = 0) := by
      intro va vb vc vd ve hv1 hv2 hv3
      have h := hall _ ((vector53 hp _).mpr ⟨va, vb, vc, vd, ve, rfl, hv1, hv2, hv3⟩)
      obtain ⟨f1, f2⟩ := forms a b c d e ua ub uc ud ue va vb vc vd ve hc hd he hu1 hu2 hu3 hv1 hv2 hv3
      constructor
      · intro h0
        rw [(f1 h0).1, div_eq_zero_iff] at h
        exact h.resolve_right h0
      · intro h0
        rw [(f2 h0).1] at h
        exact h
    have hz : ua = 0 ∧ ub = 0 ∧ uc = 0 ∧ ud = 0 ∧ ue = 0 := by
      by_cases h0 : c = 0
      · have ha : a = -1 := by linear_combination d * (h0 - hc) - hd + a * he
        subst ha
        have hb : b = 1 := by linear_combination hc - h0
        subst hb
        have t1 := (test d e 1 0 (d * e) (by linear_combination he) (by ring) (by ring)).2 h0
        have t2 := (test 0 0 0 1 1 (by ring) (by ring) (by ring)).2 h0
        have hud : ud = 0 := by linear_combination (-1) * t1
        have huc : uc = 0 := by linear_combination t2
        subst hud huc
        have hab : ua = ub := by linear_combination (-1) * hu1
        subst hab
        have hua : ua = 0 := by linear_combination ua * he - hu2 - hu3
        subst hua
        exact ⟨rfl, rfl, rfl, rfl, by linear_combination hu3⟩
      · have h1 : 1 + a * b ≠ 0 := hc ▸ h0
        have hX : (1 - d * b) / (1 + a * b) * (1 + a * b) = 1 - d * b := div_mul_cancel₀ _ h1
        have hY : (-d * a) / (1 + a * b) * (1 + a * b) = -d * a := div_mul_cancel₀ _ h1
        have t1 := (test 1 0 b ((1 - d * b) / (1 + a * b)) (b * ((1 - d * b) / (1 + a * b))) (by ring)
          (by linear_combination hX + he) (by ring)).1 h0
        have t2 := (test 0 1 a ((-d * a) / (1 + a * b)) (b * ((-d * a) / (1 + a * b)) + d) (by ring)
          (by linear_combination hY) (by ring)).1 h0
        have hub : ub = 0 := by linear_combination (-1) * t1
        have hua : ua = 0 := by linear_combination t2
        subst hub hua
        have hud : ud = 0 := by
          have : (1 + a * b) * ud = 0 := by linear_combination hu2 - a * hu3
          exact (mul_eq_zero.mp this).resolve_left h1
        subst hud
        exact ⟨rfl, rfl, by linear_combination hu1, rfl, by linear_combination hu3⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hz
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp


end C2Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_05108_c2.main := C2Proof.final
