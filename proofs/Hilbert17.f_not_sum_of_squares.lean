import FormalConjectures.HilbertProblems.«17»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @philipsaint)

/-!
Shorter proof that the Motzkin polynomial `f` is not a sum of squares.

Suppose `f = ∑ S i ^ 2` and restrict each `S i` to the lines `(X, X)`, `(X, -X)`, `(X, 0)`, `(0, X)`.
Every `S i ^ 2` is at most `f` at each point, which bounds its degree on these lines. On the two diagonals
`f = 2 X ^ 6 - 3 X ^ 4 + 1` vanishes at `±1`, so a cubic `S i` vanishes there as well, and its coefficients
of degree 0 and 2 add up to 0. On the axes `f = 1`, so `S i` is constant. Comparing coefficients gives
`S i (0, 0) = 0` for all `i`, but `f (0, 0) = 1`. The accepted proof works with the Newton polygon instead.
-/

open Polynomial Hilbert17

theorem OMA.solution : type_of% @Hilbert17.f_not_sum_of_squares := by
  rintro ⟨n, -, S, h⟩
  let F (a b : ℝ[X]) := MvPolynomial.aeval (R := ℝ) ![a, b]
  have B i a b x : (F a b (S i)).eval x ^ 2 ≤ (F a b f).eval x := by
    rw [h, map_sum, eval_finsetSum]
    simpa using Finset.single_le_sum (f := fun i => (F a b (S i)).eval x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have D i a b : (F a b (S i) ^ 2).natDegree ≤ (F a b f).natDegree := by
    by_contra! g
    refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun x => ?_)).not_isLittleO (eventually_atTop_not_isRoot _ (ne_zero_of_natDegree_gt g)).frequently (isLittleO_atTop_of_degree_lt _ _ (degree_lt_degree g))
    simpa using (B i a b x).trans (le_abs_self _)
  have K p : (F X X p).coeff 0 + (F X X p).coeff 2 + ((F X (-X) p).coeff 0 + (F X (-X) p).coeff 2) = 2 * ((F X 0 p).coeff 0 + (F X 0 p).coeff 2 + (F 0 X p).coeff 2) := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add] at *; linarith
    | monomial m c =>
      simp [F, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
      generalize m 0 = a, m 1 = b
      obtain _ | _ | _ | a := a <;> obtain _ | _ | _ | b := b <;> simp [neg_pow (X : ℝ[X]), coeff_X_pow_mul', coeff_mul_X_pow', coeff_one, coeff_X, two_mul]
  have Y i (b : ℝ[X]) (hb : b ^ 2 = X ^ 2) : (F X b (S i)).coeff 0 + (F X b (S i)).coeff 2 = 0 := by
    have e : F X b f = 2 * X ^ 6 - 3 * X ^ 4 + 1 := by
      simp [F, f]
      linear_combination (X ^ 4 + X ^ 2 * (b ^ 2 + X ^ 2) - 3 * X ^ 2) * hb
    have d := D i X b
    have e1 := B i X b 1
    have e2 := B i X b (-1)
    have : (2 * X ^ 6 - 3 * X ^ 4 + 1 : ℝ[X]).natDegree ≤ 6 := by compute_degree
    rw [e] at d e1 e2
    rw [natDegree_pow] at d
    rw [eval_eq_sum_range' (n := 4) (by omega)] at e1 e2
    simp [Finset.sum_range_succ] at e1 e2
    norm_num at e1 e2
    linarith
  have Z i : (F X 0 (S i)).coeff 0 = 0 := by
    have k := K (S i)
    have d1 := D i X 0
    have d2 := D i 0 X
    simp [F, f] at d1 d2
    rw [Y i X rfl, Y i (-X) (neg_sq X), coeff_eq_zero_of_natDegree_lt (n := 2) (p := F X 0 (S i)) (by simp [F, d1]), coeff_eq_zero_of_natDegree_lt (n := 2) (p := F 0 X (S i)) (by simp [F, d2])] at k
    linarith
  have := congrArg (fun p => (F X 0 p).coeff 0) h
  simp [pow_two, mul_coeff_zero, Z] at this
  simp [F, f] at this
