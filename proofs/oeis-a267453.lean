import OMAStatements.S_oeis_a267453

open OMA.S_oeis_a267453 PowerSeries Finset

private abbrev c (n : ℕ) (x : ℤ) := cell 131 n x

private theorem step (n : ℕ) (x : ℤ) :
    c (n+1) x = ruleOut 131 (c n (x-1)) (c n x) (c n (x+1)) := rfl

-- The left edge trails the repeating word 100 all the way to site two.
private theorem left (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (hx : x ≤ 2) :
    c n x = decide (x ≤ -(n:ℤ) ∨ (x+n)%3=0) := by
  have tab : ∀ a b d, ruleOut 131 a b d = true ↔
      (¬a=true ∧ ¬b=true) ∨ (a=true ∧ b=true ∧ d=true) := by decide
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    apply Bool.eq_iff_iff.mpr
    simp only [tab,c,cell,decide_eq_true_eq]
    omega
  | succ n _ ih =>
    apply Bool.eq_iff_iff.mpr
    rw [step,tab,ih _ (by omega),ih x hx]
    by_cases h : x ≤ 1
    · rw [ih (x+1) (by omega)]
      simp only [decide_eq_true_eq]
      omega
    · simp only [decide_eq_true_eq]
      cases c n (x+1) <;> simp only [Bool.false_eq_true, and_false, or_false, and_true] <;> omega

-- To the right of the two central sites the pattern moves four
-- positions every four steps, with a three-phase boundary.
private theorem right (n : ℕ) (hn : 5 ≤ n) :
    c n 3 = decide (n%3=0) ∧ c n 4 = decide (n%3≠2) ∧
    ∀ x : ℤ, 1 ≤ x → c n (x+4) = c (n-4) x := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by decide,by decide,fun x hx => ?_⟩
    by_cases h : x=1
    · subst x; decide
    have far (k : ℕ) (i : ℤ) (hi : k < i) : c k i = decide (k ≠ 0) := by
      induction k generalizing i with
      | zero => simp [c,cell]; omega
      | succ k ih =>
        rw [step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
        cases k <;> simp <;> rfl
    rw [far _ _ (by omega),far _ _ (by omega)]
    decide
  | succ n hn ih =>
    obtain ⟨a,b,m⟩ := ih
    have v : c (n+1) 3 = decide ((n+1)%3=0) ∧ c (n+1) 4 = decide ((n+1)%3≠2) ∧
        c (n+1) 5 = c (n+1-4) 1 := by
      have e (k : ℕ) (hk : 1 ≤ k) (x : ℤ) (lo : 1 ≤ x) (hi : x ≤ 2) :
          c k x = decide ((x+k)%3=0) := by
        rw [left k hk x hi,decide_eq_decide]; omega
      have u : c n 5 = c (n-4) 1 := m 1 le_rfl
      have w : c n 6 = c (n-4) 2 := m 2 (by decide)
      norm_num only [step]
      simp only [a,b,u,w,e n (by omega) 2 (by decide) (by decide),
        e (n-4) (by omega) 1 (by decide) (by decide),
        e (n-4) (by omega) 2 (by decide) (by decide),
        e (n+1-4) (by omega) 1 (by decide) (by decide)]
      rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h <;>
        repeat' first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
      all_goals decide
    refine ⟨v.1,v.2.1,fun x hx => ?_⟩
    by_cases h : x=1
    · subst x; exact v.2.2
    rw [show n+1-4=n-4+1 by omega,step,step,show x+4-1=x-1+4 by omega,
      show x+4+1=x+1+4 by omega,m _ (by omega),m x hx,m _ (by omega)]

private def w (n : ℕ) (x : ℤ) : ℕ := if c n x then 1 else 0

private theorem jump (n : ℕ) (hn : 1 ≤ n) : onCount 131 (n+4) =
    onCount 131 n + (if n%3=0 then 3 else if n%3=1 then 2 else 4) := by
  obtain ⟨p,q,m⟩ := right (n+4) (by omega)
  change (∑ i ∈ range (2*(n+4)+1), w (n+4) ((i:ℤ)-↑(n+4:ℕ))) =
    (∑ i ∈ range (2*n+1), w n ((i:ℤ)-n)) + _
  rw [show 2*(n+4)+1=(n+1)+(8+n) by omega,show 2*n+1=n+1+n by omega,
    sum_range_add,sum_range_add _ 8 n,sum_range_add _ (n+1) n]
  have l (i : ℕ) (hi : i ∈ range (n+1)) : w (n+4) ((i:ℤ)-↑(n+4:ℕ)) =
      w n ((i:ℤ)-n) := by
    have := mem_range.mp hi
    unfold w
    rw [left _ (by omega) _ (by omega),left _ hn _ (by omega)]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  have r (i : ℕ) : w (n+4) ((↑(n+1+(8+i):ℕ):ℤ)-↑(n+4:ℕ)) =
      w n (↑(n+1+i:ℕ)-↑n) := by
    unfold w
    rw [show (↑(n+1+(8+i):ℕ):ℤ)-↑(n+4:ℕ)=(↑(n+1+i:ℕ)-↑n)+4 by omega,
      m _ (by omega),Nat.add_sub_cancel]
  rw [sum_congr rfl l]
  simp only [r]
  have mid (i : ℕ) : (↑(n+1+i:ℕ):ℤ)-↑(n+4:ℕ) = i-3 := by omega
  simp only [mid,sum_range_succ, sum_range_zero]
  norm_num only [w, Nat.cast_ofNat, Nat.cast_zero]
  simp (disch := omega) only [p,q,left,decide_eq_true_eq]
  rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h <;>
    simp (disch := omega) only [if_pos,if_neg] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267453.main := by
  have recn : ∀ n : ℕ, 7 ≤ n → (a n : ℚ) = a (n - 3) + a (n - 4) - a (n - 7) := by
    intro n hn
    by_cases ht : n = 7
    · subst n; norm_num [show a 7 = 10 by decide +kernel,show a 4 = 5 by decide,
        show a 3 = 5 by decide,show a 0 = 0 by decide]
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8, by omega⟩
    have h := jump (k+4) (by omega)
    have j := jump (k+1) (by omega)
    rw [show (k+4)%3 = (k+1)%3 by omega] at h
    simp only [Nat.reduceSubDiff,a]
    push_cast
    qify at h j
    linarith
  refine ⟨recn,?_⟩
  have small (i : ℕ) (hi : i < 8) :
      a i = [0,2,3,5,5,8,7,10][i]?.getD 0 := by interval_cases i <;> decide +kernel
  rw [show ((1-X)^2*(1+X)*(1+X^2)*(1+X+X^2) : ℚ⟦X⟧) =
      1-X^3-X^4+X^7 by ring]
  rw [show (X*(2+3*X+5*X^2+3*X^3+3*X^4-X^5) : ℚ⟦X⟧) =
      2*X^1+3*X^2+5*X^3+3*X^4+3*X^5-X^6 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← map_ofNat (C : ℚ →+* _),
    coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  by_cases hn : n < 8
  · interval_cases n <;> simp (disch := decide) [small] <;> norm_num
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [recn n (by omega)]
