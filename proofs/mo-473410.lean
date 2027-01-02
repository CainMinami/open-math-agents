import OMAStatements.S_mo_473410
import Mathlib

/-! As in the previous proof, the first part differentiates the unit normal along coordinate lines, and the other parts use it. New: the numerator is
written as `tr H · (g ⬝ᵥ g) - g ⬝ᵥ H *ᵥ g`, so on `{P = 0}` the Hessian of `f P` is a sum of two rank one matrices and `f • H`, and the gauge rule is
matrix algebra. The degree drop of `pderiv` is read off coefficients, and the sharp degree comes from setting all three variables equal, which leaves a
single monomial. -/

open OMA.S_mo_473410 Matrix Finset Real Polynomial
open OMA.S_mo_473410 renaming pderiv → K

variable {n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

theorem c (h : DifferentiableAt ℝ f x) i : K i f x = fderiv ℝ f x (Pi.single i 1) :=
  (h.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update x i _) (by simp)).deriv

theorem e (h : ContDiff ℝ 2 f) i : Differentiable ℝ (K i f) := by
  have := (h.fderiv_right le_rfl).differentiable one_ne_zero
  rw [funext fun x ↦ c (h.differentiable two_ne_zero x) i]
  fun_prop

theorem q : mcNum f x = (hess f x).trace * (grad f x ⬝ᵥ grad f x) - grad f x ⬝ᵥ hess f x *ᵥ grad f x := by
  simp [mcNum, Bmat, lapl, trace, hess, dotProduct, mulVec, grad, one_apply, sub_mul, mul_sub, ← mul_sum, mul_assoc, mul_left_comm _ (∑ _, _)]

open MvPolynomial hiding pderiv X C
open MvPolynomial renaming pderiv → D

theorem t (p : MvPolynomial (Fin n) ℝ) i : (D i p).totalDegree ≤ p.totalDegree - 1 := Finset.sup_le fun m k ↦ by
  have := le_totalDegree (s := m + .single i 1) (p := p) (by simp_all [coeff_pderiv])
  simp_all [Finsupp.sum_add_index']
  omega

theorem OMA.solution : type_of% @OMA.S_mo_473410.main := by
  refine (and_iff_left_of_imp fun A ↦ ⟨?_, ?_, ?_, (and_iff_left_of_imp fun B ↦ ?_).2 ?_⟩).2 ?_
  · intro n P x h g
    have N : 0 < ∑ j, K j P x ^ 2 := by
      simpa [dotProduct, sq, grad] using dotProduct_star_self_pos_iff.2 g
    have D i j : HasDerivAt _ (hess P x i j) _ := ((e h j _).comp _ (hasDerivAt_update x i _).differentiableAt).hasDerivAt
    simp only [q, trace, sum_mul, dotProduct, mulVec, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ ↦ ((D i i).fun_div (.sqrt (.fun_sum fun j (_ : j ∈ univ) ↦ (D i j).fun_pow 2) (by simp [N.ne'])) (by simp [(sqrt_pos.2 N).ne'])).deriv.trans ?_
    simp [gradNorm, gradNormSq, grad, mul_assoc, mul_left_comm _ 2, ← mul_sum, mul_comm (hess _ _ _ _)]
    field_simp
    grind [sq_sqrt N.le]
  · intro n f P x a h z
    have := a.differentiable two_ne_zero
    have := h.differentiable two_ne_zero
    have := e a
    have := e h
    set F := fun y ↦ f y * P y
    have b j : K j F = K j f * P + f * K j P := by
      ext
      simp (disch := fun_prop) [F, c, fderiv_fun_mul]
      ring
    have H : hess F x = vecMulVec (grad P x) (grad f x) + vecMulVec (grad f x) (grad P x) + f x • hess P x := by
      ext i
      simp (disch := fun_prop) [hess, b, vecMulVec, grad, z, c _ i, fderiv_add, fderiv_mul]
      ring
    have G : grad F x = f x • grad P x := by
      ext
      simp [grad, b, z]
    have : mcNum F x = f x ^ 3 * mcNum P x := by
      simp [q, H, G, add_mulVec, vecMulVec_mulVec, smul_mulVec, mulVec_smul]
      grind [dotProduct_comm]
    refine ⟨this, fun k g ↦ ?_⟩
    rw [A _ F _ (a.mul h) (by simp [G, *]), A _ _ _ h g, this, show gradNorm F x = |f x| * gradNorm P x by simp [gradNorm, gradNormSq, b, z, mul_pow, ← mul_sum, sqrt_sq_eq_abs, sqrt_mul, sq_nonneg]]
    field_simp
    grind [abs]
  · intro n R x m r P z
    have g j : K j P = fun y ↦ 2 * y j := by
      ext
      simp (disch := fun_prop) [P, c, fderiv_fun_sum, fderiv_fun_pow, fderiv_fun_sub, fderiv_apply, Pi.single_apply]
    have H : hess P x = (2 : ℝ) • 1 := by
      ext
      simp (disch := fun_prop) [hess, g, c, fderiv_const_mul, fderiv_apply, Pi.single_apply, one_apply]
      grind
    have G : grad P x = (2 : ℝ) • x := by
      ext
      simp [grad, g]
    replace z := sub_eq_zero.1 z
    have S : x ⬝ᵥ x = R ^ 2 := by simp [dotProduct, ← sq, z]
    rify at m
    rw [A _ _ _ (by fun_prop) (by simp [G, ← dotProduct_self_eq_zero, S, r.ne']), q, gradNorm]
    simp [H, G, S, smul_mulVec, gradNormSq, g, mul_pow, ← mul_sum, z, r.le]
    have : (n : ℝ) - 1 ≠ 0 := by grind
    grind
  · intro x P
    have : mcNum P x = 2 * x 0 * x 1 := by
      simp [mcNum, Bmat, lapl, hess, Fin.sum_univ_three, one_apply]
      simp +unfoldPartialApp [P, K]
      ring
    simp [this]
  · intro d k P
    refine ((B 3 P).2 d k ?_).antisymm ?_
    · grind [totalDegree_add, totalDegree_X_pow]
    have a := aeval_natDegree_le (mcPoly P) le_rfl (fun _ ↦ X) (n := 1) (by simp)
    obtain ⟨d, rfl⟩ := le_iff_exists_add'.1 k
    rw [show MvPolynomial.aeval _ (mcPoly P) = C ((6 * (d + 2) ^ 3 * (d + 1) : ℕ) : ℝ) * X ^ (3 * d + 2) by
      simp [mcPoly, P, Fin.sum_univ_three, pderiv_X, Pi.single_apply, Derivation.leibniz_pow, -Nat.cast_add, -Nat.cast_ofNat]
      push_cast
      ring, natDegree_C_mul_X_pow _ _ (by positivity)] at a
    grind
  intro n P
  constructor
  · intro h
    have w i j : D i (D j P) = 0 := by grind [t P j, totalDegree_eq_zero_iff_eq_C, pderiv_C]
    simp [mcPoly, w]
  intro d k h
  refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_
  have := totalDegree_finsetSum_le (s := univ) (f := fun k ↦ D k (D k P)) (d := d - 2) fun k _ ↦ by grind [t]
  grw [totalDegree_mul, totalDegree_mul, totalDegree_sub]
  split_ifs <;> grind [t, totalDegree_zero]
