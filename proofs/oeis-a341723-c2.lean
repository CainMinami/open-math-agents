import OMAStatements.S_oeis_a341723_c2
open Polynomial OMA.S_oeis_a341723_c2

private lemma stepP (n r : ℕ) : approxP n (r+1) =
    (X+1)^n - (taylor 1 (approxP n r) - taylor (-1) (approxP n r)) := by
  rw [approxP]

private lemma stabilize (n r i : ℕ) (h : n < i + r) :
    (approxP n (r+1) - approxP n r).coeff i = 0 := by
  induction r generalizing i with
  | zero =>
    simp only [approxP, map_zero, sub_zero]
    apply coeff_eq_zero_of_natDegree_lt
    rw [← C_1, natDegree_pow, natDegree_X_add_C]
    simpa using h
  | succ r ih =>
    let d := approxP n (r+1) - approxP n r
    have hd : d.natDegree ≤ i := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      exact ih j (by omega)
    have e : approxP n (r+1+1) - approxP n (r+1) =
        taylor (-1) d - taylor 1 d := by
      unfold d
      rw [map_sub, map_sub, stepP n (r+1), stepP n r]
      abel
    rw [e, coeff_sub, sub_eq_zero]
    rcases hd.eq_or_lt with he | hl
    · subst i
      simpa only [leadingCoeff, natDegree_taylor] using
        (leadingCoeff_taylor (-1) d).trans (leadingCoeff_taylor 1 d).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hl),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact hl)]

private lemma weighted (n t : ℕ) :
    (∑ i ∈ Finset.range t, ((i : ℤ) + 1)^n * Nat.fib (i+1)) =
      (P₁ n).eval (t : ℤ) * Nat.fib t + (P₂ n).eval (t : ℤ) * Nat.fib (t+1) -
        (P₂ n).eval 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have fix : approxP n (n+1+1) - approxP n (n+1) = 0 := by
      ext i
      rw [coeff_zero]
      exact stabilize n (n+1) i (by omega)
    have eq : (P₁ n).eval (t : ℤ) = ((t : ℤ)+1)^n -
        ((P₁ n).eval ((t : ℤ)+1) - (P₂ n).eval (t : ℤ)) := by
      have f := (sub_eq_zero.mp fix).symm
      rw [stepP n (n+1)] at f
      simpa only [P₁, P₂, eval_sub, eval_pow, eval_add, eval_X, eval_one,
        taylor_eval] using congrArg (Polynomial.eval (t : ℤ)) f
    have shift : (P₂ n).eval ((t : ℤ)+1) = (P₁ n).eval (t : ℤ) := by
      simp [P₂, taylor_eval]
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, shift, Nat.fib_add_two, Nat.cast_add, eq]
    ring

private lemma taylor_derivative (a : ℤ) (p : ℤ[X]) :
    taylor a (derivative p) = derivative (taylor a p) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X,
    derivative_C, add_zero, one_mul]

private lemma derivP (n r : ℕ) :
    derivative (approxP (n+1) r) = C ((n+1 : ℕ) : ℤ) * approxP n r := by
  induction r with
  | zero => simp [approxP]
  | succ r ih =>
    rw [stepP (n+1) r, stepP n r, derivative_sub, derivative_pow, derivative_add,
      derivative_X, derivative_one, derivative_sub, ← taylor_derivative,
      ← taylor_derivative, ih, taylor_mul, taylor_mul, taylor_C, taylor_C]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma divides (n k : ℕ) (hk : 0 < k) (hlt : k < n) (hc : n.Coprime k) :
    (n : ℤ) ∣ T n k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have h := congrArg (fun p : ℤ[X] => p.coeff k) (derivP n (n+1+1))
      rw [coeff_derivative, coeff_C_mul, ← Nat.cast_succ] at h
      have hd : ((n+1 : ℕ) : ℤ) ∣ T (n+1) (k+1) * ((k+1 : ℕ) : ℤ) :=
        ⟨_, h⟩
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hd
      exact Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_right hd)

theorem OMA.solution : type_of% @OMA.S_oeis_a341723_c2.main := by
  refine ⟨weighted, ?_, ?_⟩
  · intro p k hp hk hlt
    exact divides p k hk hlt (hp.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hk h)))
  · intro m k hk hlt ho
    exact divides _ k hk hlt ((Nat.coprime_two_left.mpr ho).pow_left m)
