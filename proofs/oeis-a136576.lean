import OMAStatements.S_oeis_a136576

/-!
# The shifted Hankel transform of A136576

Source: Paul Barry, OEIS A136576 and A136577. Credit: @connoranderson.
Michael Somos provided the residue-class formula in A136577.
Feihu Liu, Ying Wang and Zihao Zhang proved this identity as Theorem 9.4
of Hankel Transform and (alpha,beta) Somos-4 Sequences, arXiv:2608.08703v2,
using periodic quadratic transformations. Here we use the three-term
recurrence of the monic polynomials directly on the column series.

The algebraic series B=1−2A has moments of the Jacobi matrix with diagonal
−2 and off-diagonals 1 and 2. In its monic orthogonal polynomial basis,
adjoining evaluation at zero to the moment matrix gives the shifted
determinant as a product of the diagonal norms and the last polynomial's
constant term. The latter is multiplied by −4 when its index increases by
four. This gives the four-step recurrence of the stated residue-class formula.
-/

namespace OMA.S_oeis_a136576
noncomputable section
section
open PowerSeries

def B : PowerSeries ℚ := PowerSeries.mk moment

theorem B_eq : B = 1 + X*((-2)*B + 2*(X*B^2)) := by
  ext (_ | _ | t)
  · simp [B, moment]
  · norm_num [B, moment]; rw [map_ofNat]
  simp [neg_mul, two_mul, pow_two, coeff_one]
  simp [coeff_mul, B,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, moment]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => moment i * moment (t-i))]
  ring

def columnGF (k : ℕ) : PowerSeries ℚ := X^k * B^(k+1)

theorem columnGF_boundary : columnGF 0 = 1 + X*((-2)*columnGF 0 + 2*columnGF 1) := by
  simpa [columnGF] using B_eq

theorem columnGF_step (k : ℕ) : columnGF (k+1) =
    X*(columnGF k+(-2)*columnGF (k+1)+2*columnGF (k+2)) := by
  have h := congrArg (fun f : PowerSeries ℚ => (X^(k+1)*B^(k+1))*f) B_eq
  simp only [columnGF,pow_succ] at h ⊢
  linear_combination h

end

open Matrix Polynomial

def P : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X+2
  | j+2 => (X+2)*P (j+1)-2*P j

theorem P_degree (j : ℕ) : (P j).IsMonicOfDegree j := by
  have hl : (X+2 : ℚ[X]).IsMonicOfDegree 1 := by
    rw [← Polynomial.C_ofNat (R := ℚ) (n := 2)]
    exact ⟨natDegree_X_add_C _,monic_X_add_C _⟩
  induction j using Nat.twoStepInduction with
  | zero => simp [P]
  | one => exact hl
  | more j h₀ h₁ =>
    have hh := hl.mul h₁
    rw [show 1+(j+1)=j+2 by omega] at hh
    apply hh.sub
    rw [← Polynomial.C_ofNat (R:=ℚ) (n:=2),natDegree_C_mul (by norm_num : (2:ℚ)≠0),
      h₀.natDegree_eq]
    omega

-- The moment functional is determined by its values on the monomial basis.
def functional : ℚ[X] →ₗ[ℚ] ℚ := (basisMonomials ℚ).constr ℚ moment

@[simp] theorem functional_X (i : ℕ) : functional (X^i) = moment i := by
  simpa [functional, monomial_one_right_eq_X_pow] using (basisMonomials ℚ).constr_basis ℚ moment i

theorem column (i j : ℕ) :
    functional (X^i*P j) = 2^j * PowerSeries.coeff i (columnGF j) := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => simp [P, columnGF, B]
  | one =>
    have h := congrArg (PowerSeries.coeff (i+1)) columnGF_boundary
    simp [PowerSeries.coeff_one, neg_mul, two_mul, columnGF, B] at h
    rw [P, show X^i*(X+2) = X^(i+1)+X^i+X^i by ring, map_add, map_add]
    simp [columnGF, B]
    linarith only [h]
  | more j a b =>
    have h := congrArg (PowerSeries.coeff (i+1)) (columnGF_step j)
    simp [neg_mul, two_mul] at h
    rw [P, show X^i*((X+2)*P (j+1)-2*P j) =
      X^(i+1)*P (j+1) + 2 • (X^i*P (j+1)) - 2 • (X^i*P j) by simp; ring]
    rw [map_sub, map_add, map_nsmul, map_nsmul, a, b, b]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_succ]
    linear_combination 2^j*2*h

theorem orth_monomial (i j : ℕ) (hi : i≤j) : functional (X^i*P j) =
    if i=j then 2^j else 0 := by
  rw [column, columnGF, PowerSeries.coeff_X_pow_mul']
  rcases hi.eq_or_lt with rfl | h
  · simp [B,moment]
  · simp [h.not_ge,h.ne]

/-- Adjoin the evaluation-at-zero row to a moment matrix and change its
columns to a monic orthogonal system. Expansion along that row gives the
Hankel determinant with moments shifted by one. -/
theorem shifted_det (P : ℕ → ℚ[X]) (hp : ∀ j, (P j).IsMonicOfDegree j)
    (L : ℚ[X] →ₗ[ℚ] ℚ) (norm : ℕ → ℚ)
    (horth : ∀ i j : ℕ, i ≤ j → L (X^i * P j) = if i=j then norm j else 0) (N : ℕ) :
    (Matrix.of fun i j : Fin N => L (X^(i.val+j.val+1))).det =
      (-1 : ℚ)^N * (∏ i : Fin N, norm i.val) * (P N).coeff 0 := by
  classical
  let A := Matrix.of fun i j : Fin (N+1) =>
    if i.val<N then L (X^(i.val+j.val)) else if j.val=0 then (1:ℚ) else 0
  let C := Matrix.of fun i j : Fin (N+1) => (P j.val).coeff i.val
  have hc : C.det = 1 := det_matrixOfPolynomials (fun j : Fin (N+1) => P j.val)
    (fun j => (hp j.val).natDegree_eq) (fun j => (hp j.val).monic)
  have hAC (i j : Fin (N+1)) (hi : i.val<N) :
      (A*C) i j = L (X^i.val * P j.val) := by
    have hexp := (P j.val).as_sum_range_C_mul_X_pow' (n:=N+1)
      (by rw [(hp j.val).natDegree_eq]; exact j.isLt)
    rw [← Fin.sum_univ_eq_sum_range (fun x : ℕ => Polynomial.C ((P j.val).coeff x)*X^x)] at hexp
    have h := congrArg (fun z : ℚ[X] => L (X^i.val*z)) hexp
    simp only [Finset.mul_sum,map_sum] at h
    rw [h,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [A,C,Matrix.of_apply,hi,if_true]
    rw [show (X^i.val*(Polynomial.C ((P j.val).coeff a.val)*X^a.val) : ℚ[X]) =
      (P j.val).coeff a.val • X^(i.val+a.val) by rw [smul_eq_C_mul,pow_add]; ring,
      map_smul,smul_eq_mul,mul_comm]
  have last (j : Fin (N+1)) : (A*C) (Fin.last N) j = (P j.val).coeff 0 := by
    simp [Matrix.mul_apply,A,C]
  have tri : (A*C).IsLowerTriangular := by
    intro i j hij
    have hi : i.val<N := by have := j.isLt; change i.val<j.val at hij; omega
    rw [hAC i j hi,horth _ _ (by exact le_of_lt hij),if_neg (by change i.val<j.val at hij; omega)]
  have detAC : (A*C).det = (∏ i : Fin N, norm i.val) * (P N).coeff 0 := by
    rw [det_of_isLowerTriangular _ tri,Fin.prod_univ_castSucc,last]
    simp only [Fin.val_last]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [hAC i.castSucc i.castSucc i.isLt,horth _ _ le_rfl,if_pos rfl]
    rfl
  have lap : A.det = (-1 : ℚ)^N * (Matrix.of fun i j : Fin N => L (X^(i.val+j.val+1))).det := by
    rw [det_succ_row A (Fin.last N), Finset.sum_eq_single (0 : Fin (N+1))]
    · simp [A, Fin.succAbove_last, Matrix.submatrix, Nat.add_assoc]
    · intro j _ h; simp [A,h]
    · simp
  rw [det_mul,hc,mul_one,lap] at detAC
  rw [mul_assoc, ← detAC, ← mul_assoc, ← mul_pow]
  norm_num

def scalarFactor (N : ℕ) : ℚ := (∏ i : Fin N, (2:ℚ)^i.val)/2^N

theorem hankel_formula (n : ℕ) : hankel n = scalarFactor (n+1)*(P (n+1)).coeff 0 := by
  let N:=n+1
  let A:=Matrix.of fun i j : Fin N => functional (X^(i.val+j.val+1))
  have eqn := shifted_det P P_degree functional (fun j => (2:ℚ)^j) orth_monomial N
  have hs : hankel n = ((-1/2:ℚ) • A).det := by
    unfold hankel
    congr 1
    ext i j
    simp [A,Matrix.smul_apply,functional_X]
    ring
  rw [hs,det_smul,Fintype.card_fin]
  change (-1/2:ℚ)^N*A.det = _
  rw [show A.det = _ from eqn]
  change _ = scalarFactor N * (P N).coeff 0
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num [scalarFactor, div_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem scalar_zero : scalarFactor 0 = 1 := by simp [scalarFactor]
theorem scalar_succ (N : ℕ) : scalarFactor (N+1) = scalarFactor N*2^N/2 := by
  simp only [scalarFactor,Fin.prod_univ_castSucc,Fin.val_last,Fin.val_castSucc,pow_succ]
  ring

theorem scalar_four (N : ℕ) : scalarFactor (N+4) = scalarFactor N*2^(4*N+2) := by
  rw [show N+4=N+1+1+1+1 by omega,scalar_succ,scalar_succ,scalar_succ,scalar_succ]
  rw [show 4*N+2=N+N+N+N+2 by omega]
  simp only [pow_succ,pow_add]
  ring

theorem endpoint_step (j : ℕ) : (P (j+2)).coeff 0 = 2*(P (j+1)).coeff 0-2*(P j).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,P]
  simp

theorem endpoint_four (j : ℕ) : (P (j+4)).coeff 0 = -4*(P j).coeff 0 := by
  have a := endpoint_step j
  have b := endpoint_step (j+1)
  have c := endpoint_step (j+2)
  linear_combination c + 2*b + 2*a

theorem hankel_four (n : ℕ) : hankel (n+4) = -(2:ℚ)^(4*n+8)*hankel n := by
  rw [hankel_formula,hankel_formula,show n+4+1=n+1+4 by omega,scalar_four,endpoint_four]
  rw [show 4*(n+1)+2=4*n+6 by omega]
  simp only [pow_add]
  ring

theorem closed_four (n : ℕ) : closedForm (n+4) = -(2:ℚ)^(4*n+8)*closedForm n := by
  have esq : (n+4)^2/4=n^2/4+(2*n+4) := by
    rw [show (n+4)^2=n^2+(2*n+4)*4 by ring,Nat.add_mul_div_right _ _ (by decide)]
  have ep : (4:ℚ)^(2*n+4)=(2:ℚ)^(4*n+8) := by
    rw [show (4:ℚ)=2^2 by norm_num, ← pow_mul]
    congr 1
    ring
  dsimp [closedForm]
  rw [show (n+4+2)%4=(n+2)%4 by omega,
    show (n+4+2)/4=(n+2)/4+1 by omega,esq,pow_add,ep,pow_succ]
  split_ifs <;> ring

theorem value : ∀ n : ℕ, hankel n = closedForm n
  | 0 | 1 | 2 | 3 => by
    rw [hankel_formula]
    norm_num [scalar_succ,scalar_zero,closedForm,P,coeff_zero_eq_eval_zero]
  | n+4 => by rw [hankel_four,closed_four,value n]

end
end OMA.S_oeis_a136576

theorem OMA.solution : type_of% @OMA.S_oeis_a136576.main := OMA.S_oeis_a136576.value
