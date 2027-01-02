import OMAStatements.S_oeis_a266610

set_option maxHeartbeats 480000 in
open OMA.S_oeis_a266610 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266610.main := by
  -- In coordinates measured from the right edge the state has period four.
  let cell (r : ℕ) (i : ℤ) : Bool :=
    if r=0 then decide (i=0)
    else if r=1 then decide (i < 0 ∨ 2 < i)
    else if r=2 then decide (i=0 ∨ i=2)
    else decide (i≠0 ∧ i≠1 ∧ i≠3 ∧ i≠4)
  have so (n : ℕ) (i : ℤ) : state 41 n (↑n-i) = cell (n%4) i := by
    induction n generalizing i with
    | zero => simp [state,cell]
    | succ n ih =>
      rw [state,step, Nat.cast_succ, show (n:ℤ)+1-i-1=n-i by ring,
        show (n:ℤ)+1-i=(n:ℤ)-(i-1) by ring, show (n:ℤ)-(i-1)+1=n-(i-2) by ring,ih,ih,ih,
        show (n+1)%4=(n%4+1)%4 by omega]
      have ht : n%4 < 4 := by omega
      generalize n%4 = t at *
      interval_cases t <;> rcases (show i < 0 ∨ 6 < i ∨ (0 ≤ i ∧ i ≤ 6) by omega) with h|h|⟨a,b⟩
      all_goals first
        | interval_cases i <;> decide
        | norm_num [cell]; simp (disch := omega) only [decide_eq_true, decide_eq_false]; decide
  have form (n : ℕ) : (a n : ℚ) = if n%2=0 then 5^((n%4)/2)
      else 2*4^n+2-10*((n%4:ℕ):ℚ) := by
    have K (f : ℕ → ℚ) (v : ℚ) (e : ∑ i ∈ range (2*n+1), f i = v)
        (h : ∀ i < 2*n+1, ((cell (n%4) i).toNat:ℚ)*2^i=f i) : (a n : ℚ) = v := by
      rw [a,rowValue,← e]
      push_cast
      apply sum_congr rfl
      intro i hi
      rw [so,h _ (mem_range.mp hi)]
    rw [show n%2=n%4%2 by omega]
    have ht : n%4 < 4 := by omega
    generalize hr : n%4 = r at ht ⊢
    interval_cases r
    case' «0» => refine K (fun i => if i = 0 then 1 else 0) _ ?_ ?_
    case' «1» => refine K (fun i => 2 ^ i - ((if i = 0 then 1 else 0) + (if i = 1 then 2 else 0) + if i = 2 then 4 else 0)) _ ?_ ?_
    case' «2» => refine K (fun i => (if i = 0 then 1 else 0) + if i = 2 then 4 else 0) _ ?_ ?_
    case' «3» => refine K (fun i => 2 ^ i - ((if i = 0 then 1 else 0) + (if i = 1 then 2 else 0) + (if i = 3 then 8 else 0) + if i = 4 then 16 else 0)) _ ?_ ?_
    all_goals try
      rintro (_|_|_|_|_|i) hi <;> norm_num [cell,hr]
      all_goals first | omega | simp (disch := omega) [decide_eq_true,decide_eq_false]
    all_goals simp (disch := omega) only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_range, if_pos]
    all_goals norm_num
    all_goals (rw [geom_sum_eq (by norm_num), pow_succ, pow_mul]; norm_num; ring)
  have recQ (n : ℕ) : (a (n+6):ℚ) = 16*a (n+4) + a (n+2) - 16*a n := by
    simp only [form,show (n+6)%4=(n+2)%4 by omega, show (n+4)%4=n%4 by omega,
      show (n+6)%2=n%2 by omega, show (n+4)%2=n%2 by omega, show (n+2)%2=n%2 by omega]
    split <;> ring
  refine ⟨?_,?_,fun n hn => by rw [form, if_neg (by rw [Nat.odd_iff] at hn; omega)],
    fun n hn => by rw [form, if_pos (Nat.even_iff.mp hn)]⟩
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    simp only [show k+6-2=k+4 by omega,show k+6-4=k+2 by omega,Nat.add_sub_cancel]
    exact_mod_cast recQ k
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k+6) = 16*g (k+4) + g (k+2) - 16*g k := by subst g; exact recQ
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ : g 0=1 ∧ g 1=0 ∧ g 2=5 ∧ g 3=100 ∧ g 4=1 ∧ g 5=2040 := by
    subst g
    norm_num [form]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 + X ^ 2)) =
    g - 16 * (g * X ^ 2) - g * X ^ 4 + 16 * (g * X ^ 6) by intro; ring]
  rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
