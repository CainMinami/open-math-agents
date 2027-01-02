import OMAStatements.S_oeis_a267210

namespace OMA.S_oeis_a267210

open PowerSeries

def fl : ℕ → ℕ
  | 0 => 2004
  | 1 => 2298
  | 2 => 1311
  | _ => 3747

def Vnat (t a : ℕ) : Bool :=
  if t < a then decide (t % 2 = 1)
  else if t - a ≤ 1 then decide (t % 2 = 0 ∨ t - a = 1)
  else if a = 0 then decide (t % 3 ≠ 0)
  else (fl (t % 4)).testBit ((t - a) % 12)

def V (t : ℕ) (x : ℤ) : Bool := Vnat t x.natAbs

def r109 (l m r : Bool) : Bool :=
  Nat.testBit 109 (4 * l.toNat + 2 * m.toNat + r.toNat)

lemma r109_symm (l m r : Bool) : r109 l m r = r109 r m l := by
  cases l <;> cases m <;> cases r <;> rfl


-- Away from the centre a translation by (12,12) preserves the pattern.
private lemma diagonal (t a : ℕ) (h : 0 < a) : Vnat (t+12) (a+12) = Vnat t a := by
  simp [Vnat, h.ne', Nat.add_mod, show (12:ℕ)%4=0 by decide]

-- At least two places behind the front it is already periodic in time.
private lemma later (t a : ℕ) (h : a+2 ≤ t) : Vnat (t+12) a = Vnat t a := by
  simp (disch := omega) only [Vnat,if_neg,show (t+12)%3=t%3 by omega,
    show (t+12)%4=t%4 by omega,show (t+12-a)%12=(t-a)%12 by omega]

private def prev (a : ℕ) := if a = 0 then 1 else a-1

private lemma grid : ∀ u < 29, ∀ b < 14,
    r109 (Vnat u (prev b)) (Vnat u b) (Vnat u (b+1)) = Vnat (u+1) b := by decide +kernel

private lemma transition (t a : ℕ) :
    r109 (Vnat t (prev a)) (Vnat t a) (Vnat t (a+1)) = Vnat (t+1) a := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    by_cases h : t+1 < a
    · simp (disch := omega) only [prev,Vnat,if_neg,if_pos]
      rcases Nat.mod_two_eq_zero_or_one t with p|p
      · rw [p,show (t+1)%2=1 by omega]; decide
      · rw [p,show (t+1)%2=0 by omega]; decide
    by_cases ha : 14 ≤ a
    · obtain ⟨b,rfl⟩ : ∃ b, a=b+12 := ⟨a-12,by omega⟩
      obtain ⟨u,rfl⟩ : ∃ u, t=u+12 := ⟨t-12,by omega⟩
      rw [show prev (b+12)=prev b+12 by simp [prev,show b ≠ 0 by omega]; omega,
        show b+12+1=b+1+12 by omega, show u+12+1=u+1+12 by omega]
      simp (disch := first | omega | unfold prev; split <;> omega) only [diagonal]
      exact ih u (by omega) b
    by_cases ht : 29 ≤ t
    · obtain ⟨u,rfl⟩ : ∃ u, t=u+12 := ⟨t-12,by omega⟩
      rw [show u+12+1=u+1+12 by omega]
      simp (disch := first | omega | unfold prev; split <;> omega) only [later]
      exact ih u (by omega) a
    exact grid t (by omega) a (by omega)

lemma state_eq_V (t : ℕ) (x : ℤ) : state 109 t x = V t x := by
  induction t generalizing x with
  | zero =>
    unfold state V Vnat
    by_cases hx : x = 0
    · subst hx; rfl
    · rw [if_pos (Int.natAbs_pos.mpr hx)]; simp [hx]
  | succ t ih =>
    change r109 (state 109 t (x - 1)) (state 109 t x) (state 109 t (x + 1)) = V (t + 1) x
    rw [ih, ih, ih]
    rcases Nat.eq_zero_or_pos x.natAbs with ha0 | hapos
    · have hx0 := Int.natAbs_eq_zero.mp ha0; subst hx0; exact transition t 0
    · rcases le_or_gt 0 x with hx | hx
      · have h1 : (x - 1).natAbs = x.natAbs - 1 := by omega
        have h2 : (x + 1).natAbs = x.natAbs + 1 := by omega
        unfold V; rw [h1, h2]; simpa [prev, hapos.ne'] using transition t x.natAbs
      · have h1 : (x - 1).natAbs = x.natAbs + 1 := by omega
        have h2 : (x + 1).natAbs = x.natAbs - 1 := by omega
        unfold V; rw [h1, h2, r109_symm]; simpa [prev, hapos.ne'] using transition t x.natAbs

lemma c_val (n : ℕ) : c n = if n = 0 then 1 else if n % 3 = 0 then 0 else 1 := by
  unfold c; rw [state_eq_V]; unfold V Vnat
  simp only [Int.natAbs_zero, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte]
  rcases n with _ | _ | n
  · rfl
  · rfl
  · rw [if_neg (by omega)]; by_cases h : (n + 2) % 3 = 0 <;> simp [h]

lemma a_succ (n : ℕ) : a (n + 1) = 2 * a n + c (n + 1) := by
  rw [a, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, a, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring


lemma rec_main (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 2 * a (n - 1) + a (n - 3) - 2 * a (n - 4) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
  change (a (m+3+1) : ℤ) = 2*a (m+3) + a (m+1) - 2*a m
  rw [a_succ (m+3), a_succ m]
  push_cast
  have hc : c (m+4) = c (m+1) := by simp [c_val, show (m+4)%3=(m+1)%3 by omega]
  rw [show m+3+1=m+4 by rfl,hc]
  ring

end OMA.S_oeis_a267210

open PowerSeries OMA.S_oeis_a267210 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267210.main := by
  refine ⟨rec_main, ?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  rw [show A * ((1-X)*(1-2*X)*(1+X+X^2)) =
    A - C 2 * (A*X^1) - A*X^3 + C 2 * (A*X^4) by rw [map_ofNat]; ring]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_one,A,coeff_mk]
  by_cases h : 3 < n
  · have hr : (a n : ℚ) = 2*a (n-1) + a (n-3) - 2*a (n-4) := by exact_mod_cast rec_main n h
    simp (disch := omega) only [if_pos,if_neg]
    linarith
  · interval_cases n <;> norm_num <;> decide +kernel
