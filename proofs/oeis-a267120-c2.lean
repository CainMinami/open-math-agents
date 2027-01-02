import OMAStatements.S_oeis_a267120_c2

open Polynomial Finset OMA.S_oeis_a267120_c2

namespace A267120
noncomputable section

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + k

lemma twice (k : ℕ) : 2 * tri k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri]; nlinarith

def P (q a : ℚ) (N : ℕ) : ℚ[X] :=
  ∏ i ∈ range N, (1 + C (a * q^i) * X)

lemma first (q a : ℚ) (N : ℕ) :
    P q a (N+1) = P q (a*q) N + C a * P q (a*q) N * X := by
  unfold P
  rw [prod_range_succ']
  simp only [pow_succ', ← mul_assoc, pow_zero, mul_one]
  ring

lemma binom (q a : ℚ) (N m : ℕ) :
    (P q a N).coeff m = a^m * q^(tri m) * eval q (gauss N m) := by
  induction N generalizing a m with
  | zero =>
    cases m <;> simp [P, gauss, tri, coeff_one]
  | succ N ih =>
    rw [first, coeff_add]
    cases m with
    | zero => simp [ih, gauss, tri]
    | succ m =>
      rw [coeff_mul_X, coeff_C_mul, ih, ih, gauss, eval_add, eval_mul,
        eval_pow, eval_X, tri, mul_pow, mul_pow, pow_add]
      ring

lemma deval (q : ℚ) (hq : q ≠ 0) (k : ℕ) :
    eval (q + q⁻¹) (D k) = q^k + (q⁻¹)^k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [D]
  | one => simp [D]
  | more k h h' =>
    rw [D, eval_sub, eval_mul, eval_X, h', h]
    simp only [pow_succ]
    field_simp
    ring

lemma symmProd (q : ℚ) (hq : q ≠ 0) (N : ℕ) :
    (1 + X) * ∏ k ∈ range N,
      (1 + X^2 + X * C (q^(k+1) + (q⁻¹)^(k+1))) =
    P q ((q⁻¹)^N) (2*N+1) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show 2*(N+1)+1 = (2*N+1+1)+1 by omega]
    have h : (q⁻¹)^(N+1)*q = (q⁻¹)^N := by rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    have e : (q⁻¹)^N * q^(2*N+1) = q^(N+1) := by
      rw [show 2*N+1 = N+(N+1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hq, one_pow, one_mul]
    have t : C (q^(N+1)) * C ((q⁻¹)^(N+1)) = (1 : ℚ[X]) := by
      rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hq, one_pow, map_one]
    rw [first q ((q⁻¹)^(N+1)), h, show P q ((q⁻¹)^N) (2*N+1+1) =
        P q ((q⁻¹)^N) (2*N+1) * (1 + C (q^(N+1))*X) by
          unfold P; rw [prod_range_succ, e], map_add]
    linear_combination -P q ((q⁻¹)^N) (2*N+1) * X^2 * t

lemma evalRingHom_apply (x : ℚ) (p : ℚ[X]) : evalRingHom x p = eval x p := rfl

lemma balance (m n : ℕ) : g m n + tri m = (n + m/2)*m := by
  have ht := twice m
  unfold g
  split
  · have h : m = 2*(m/2)+1 := by omega
    nlinarith [congrArg (fun a : ℕ => a*m) h]
  · have h : m = 2*(m/2) := by omega
    rw [show (2*n+1)*m/2 = (2*n+1)*(m/2) by
      conv => lhs; rw [h, ← mul_assoc, mul_comm (2*n+1) 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]]
    nlinarith [congrArg (fun a : ℕ => a*m) h, congrArg (fun a : ℕ => a*n) h]

lemma identity (m n : ℕ) (q : ℚ) (hq : q ≠ 0) :
    q^(g m n) * eval (q + q⁻¹) (row m n) =
      eval q (gauss (2*(n+m/2)+1) m) := by
  unfold row
  rw [← evalRingHom_apply, ← coeff_map]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_C,
    evalRingHom_apply, deval q hq]
  rw [symmProd q hq, binom, ← pow_mul, ← mul_assoc, ← mul_assoc,
    mul_right_comm (q^(g m n)), ← pow_add, balance, ← mul_pow,
    mul_inv_cancel₀ hq, one_pow, one_mul]

def expansion (p : ℚ[X]) (d : ℕ) : ℚ[X] :=
  ∑ k ∈ range (d+1), C (p.coeff k) * (1+X^2)^k * X^(d-k)

lemma expand_eval (p : ℚ[X]) (d : ℕ) (hd : p.natDegree ≤ d) (q : ℚ) (hq : q ≠ 0) :
    eval q (expansion p d) = q^d * eval (q+q⁻¹) p := by
  unfold expansion
  rw [eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
  rw [show 1+q^2 = q*(q+q⁻¹) by rw [mul_add, mul_inv_cancel₀ hq]; ring, mul_pow,
    show q^d = q^k * q^(d-k) by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]]
  ring

lemma atZero (p : ℚ[X]) : eval 0 (expansion p p.natDegree) = p.leadingCoeff := by
  unfold expansion
  rw [eval_finsetSum, sum_range_succ, sum_eq_zero]
  · simp
  · intro k hk
    simp [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.mp hk))]

lemma extNZ (p r : ℚ[X]) (h : ∀ q : ℚ, q ≠ 0 → eval q p = eval q r) : p = r := by
  apply eq_of_infinite_eval_eq
  exact (Set.finite_singleton (0 : ℚ)).infinite_compl.mono fun x hx => h x hx

lemma finish (p r : ℚ[X]) (d : ℕ)
    (h : ∀ q : ℚ, q ≠ 0 → q^d * eval (q+q⁻¹) p = eval q r) :
    expansion p d = r := by
  have hd : p.natDegree ≤ d := by
    by_contra! ht
    have he : expansion p p.natDegree = X^(p.natDegree-d) * r := by
      apply extNZ
      intro q hq
      rw [expand_eval p _ le_rfl q hq, eval_mul, eval_pow, eval_X, ← h q hq,
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel ht.le]
    have hz := atZero p
    rw [he, eval_mul, eval_pow, eval_X, zero_pow (Nat.sub_ne_zero_of_lt ht), zero_mul] at hz
    have hp := leadingCoeff_eq_zero.mp hz.symm
    simp [hp] at ht
  exact extNZ _ _ fun q hq => (expand_eval p d hd q hq).trans (h q hq)

end
end A267120

theorem OMA.solution : type_of% @OMA.S_oeis_a267120_c2.main := by
  intro m n
  exact A267120.finish _ _ _ (A267120.identity m n)

