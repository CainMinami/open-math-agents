import OMAStatements.S_oeis_a026970

open PowerSeries Finset OMA.S_oeis_a026970

-- Proof of Colin Barker's conjectures in OEIS A026970 (statement by @ivillar).
-- Reflecting the row turns the weighted sum into a multiple of the row sum.
private lemma mirror (n k : ℕ) (h : k ≤ n) : T n (n-k) = T n k := by
  induction n generalizing k with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    rw [T,T]
    split_ifs <;> try omega
    rw [show n+1-k-1=n-k by omega, show n+1-k=n-(k-1) by omega,
        ih k (by omega), ih (k-1) (by omega),add_comm]

private def S (n : ℕ) := ∑ k ∈ range (n+1), T n k

private lemma twice (n : ℕ) : 2*a n = (n+2)*S n := by
  rw [two_mul, a, S]
  nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [Nat.add_sub_cancel,mirror n i (by omega),← add_mul,show n-i+1+(i+1)=n+2 by omega]

-- The two sums of interior terms omit opposite pairs of boundary entries.
private lemma rows (m : ℕ) : S (m+4) + 2 + 2*((3*(m+3)-1)/2) =
    2*((3*(m+4)-1)/2) + 2*S (m+3) := by
  have interior (j : ℕ) (hj : j ∈ range (m+1)) :
      T (m+4) (j+2) = T (m+3) (j+1) + T (m+3) (j+2) := by
    rw [mem_range] at hj
    rw [T,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  rw [S,sum_range_succ,sum_range_succ,sum_range_succ',sum_range_succ',
    sum_congr rfl interior,sum_add_distrib]
  conv_rhs =>
    rhs
    rw [two_mul,S]
    lhs
    rw [sum_range_succ,sum_range_succ,sum_range_succ']
  conv_rhs =>
    rhs
    rhs
    rw [sum_range_succ,sum_range_succ',sum_range_succ']
  have edge (n k : ℕ) (h : 2 ≤ n) (b : k=0 ∨ k=n ∨ k=1 ∨ k+1=n) :
      T n k = if k=0 ∨ k=n then 1 else (3*n-1)/2 := by
    cases n with
    | zero => omega
    | succ n => rw [T]; split_ifs <;> omega
  simp (disch := omega) only [edge,if_neg,true_or,or_true,if_true,Nat.add_assoc,Nat.reduceAdd]
  omega

private lemma total : ∀ n, 0 < n → 3*(S n : ℤ) = 2^(n+2)-3-(-1)^n
  | 0, h => by omega
  | 1, _ | 2, _ | 3, _ => by decide
  | m+4, _ => by
    have ih := total (m+3) (by omega)
    have := rows m
    rcases Nat.even_or_odd m with e | e
    · have := Nat.even_iff.mp e
      simp only [pow_add,e.neg_one_pow] at ih ⊢
      norm_num at ih ⊢
      omega
    · have := Nat.odd_iff.mp e
      simp only [pow_add,e.neg_one_pow] at ih ⊢
      norm_num at ih ⊢
      omega

private lemma formula (n : ℕ) (hn : 0 < n) :
    (a n : ℚ) = -((-1)^n-2^(n+2)+3)*(n+2)/6 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (twice n)
  have k := congrArg (Int.cast : ℤ → ℚ) (total n hn)
  push_cast at h k
  linear_combination h / 2 + ((n:ℚ)+2) / 6 * k

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026970.main := by
  have recu (n : ℕ) (h : 6 < n) : (a n : ℚ) =
      4*a (n-1) - 2*a (n-2) - 8*a (n-3) + 7*a (n-4) + 4*a (n-5) - 4*a (n-6) := by
    obtain ⟨m,rfl⟩ : ∃ m, n=m+7 := ⟨n-7,by omega⟩
    simp (disch := omega) only [formula,Nat.add_sub_assoc,Nat.reduceSub,pow_add]
    push_cast
    ring
  refine ⟨formula,fun n h => ?_,?_⟩
  · exact_mod_cast recu n h
  rw [G,eq_mul_inv_iff_mul_eq (by simp)]
  set F := PowerSeries.mk (fun n => (a n : ℚ))
  rw [show F*((1-X)^2*(1+X)^2*(1-2*X)^2) =
      F - C 4*(F*X^1) + C 2*(F*X^2) + C 8*(F*X^3) - C 7*(F*X^4) -
      C 4*(F*X^5) + C 4*(F*X^6) by simp only [map_ofNat]; ring]
  have nc (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) :=
    (map_ofNat C k).symm
  ext n
  simp only [F,nc,map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_one,coeff_X,coeff_C]
  by_cases h : 6 < n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recu n h]
  · have zero : a 0 = 1 := by decide
    interval_cases n <;> norm_num [zero,formula]
