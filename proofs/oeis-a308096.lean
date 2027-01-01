import OMAStatements.S_oeis_a308096

open OMA.S_oeis_a308096 Finset PowerSeries

-- Shifting each side up by one adds the old degenerate triangles to
-- the count. Their contribution is a single arithmetic progression.
def triRow (g : ℕ → ℕ) (r k : ℕ) := ∑ u ∈ range ((r-k)/2+1-k),
  if r-(k+u)-k < k+u+k then g (k+u) else 0

def T (g : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r/3+1), triRow g r (j)

lemma shift (g : ℕ → ℕ) (r k : ℕ) :
    triRow g (r+3) (k+1) = triRow (fun i => g (i+1)) r k +
      (if r%2 = 0 ∧ 4*k ≤ r then g (r/2+1-k) else 0) := by
  have e : (if r%2 = 0 ∧ 4*k ≤ r then g (r/2+1-k) else 0) =
      ∑ u ∈ range ((r-k)/2+1-k), if r = 4*k+2*u then g (r/2+1-k) else 0 := by
    rw [sum_eq_single (r/2-2*k)]
    · split_ifs <;> omega
    · intro b _ h; split_ifs <;> omega
    · rw [mem_range]; intro h; split_ifs <;> omega
  unfold triRow
  rw [show (r+3-(k+1))/2+1-(k+1) = (r-k)/2+1-k by omega, e, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  split_ifs <;> first | omega | simp only [zero_add,add_zero]; congr 1; omega

lemma zeroRow (g : ℕ → ℕ) (r : ℕ) : triRow g r 0 = 0 := by
  unfold triRow
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  exact if_neg (by omega)

lemma step3 (g : ℕ → ℕ) (r : ℕ) :
    T g (r+3) = T (fun i => g (i+1)) r +
      if r%2 = 0 then ∑ j ∈ range (r/4+1), g (r/2+1-j) else 0 := by
  unfold T
  rw [show (r+3)/3 = r/3+1 by omega, sum_range_succ', zeroRow, add_zero]
  simp only [shift g r, sum_add_distrib]
  congr 1
  split
  · rw [← sum_filter]
    have eq : (range (r/3+1)).filter (fun j => r%2 = 0 ∧ 4*(j) ≤ r) = range (r/4+1) := by
      ext j; simp; omega
    rw [eq]
  · exact sum_eq_zero fun j _ => if_neg (by omega)

lemma a_eq (n : ℕ) : a n = T id n := by
  have conv (k x : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Icc k x, f i = ∑ j ∈ range (x+1-k), f (k+j) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  unfold a T
  rw [conv,Nat.add_sub_cancel,sum_range_succ',zeroRow,add_zero]
  refine sum_congr rfl fun s _ => ?_
  unfold triRow
  rw [sum_filter,conv, Nat.add_comm s 1]; rfl

def N := T (fun _ => 1)
def D (r : ℕ) := if r%2 = 0 then ∑ j ∈ range (r/4+1), (r/2+1-j) else 0

lemma addN (r : ℕ) : N (r+3) = N r + if r%2 = 0 then r/4+1 else 0 := by
  unfold N
  rw [step3]; simp

lemma addS (r : ℕ) : a (r+3) = a r + N r + D r := by
  rw [a_eq,a_eq,step3]
  unfold N D
  simp only [id_eq]
  congr 1
  unfold T triRow
  simp only [← sum_add_distrib, id_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp

lemma delta (r : ℕ) (_hr : 1 ≤ r) :
    D (r+8) + D r = 2*D (r+4) + if r%2 = 0 then 3 else 0 := by
  have h (s : ℕ) :
      D (s+4) = D s + if s%2 = 0 then 2*(s/4+1) + (s/2+2-s/4) else 0 := by
    unfold D
    rw [show (s+4)%2 = s%2 by omega,show (s+4)/4+1 = s/4+1+1 by omega]
    split
    · have e : ∀ j ∈ range (s/4+1), (s+4)/2+1-j = s/2+1-j+2 := by
        simp only [mem_range]; intros; omega
      rw [sum_range_succ,sum_congr rfl e,sum_add_distrib,sum_const,card_range,smul_eq_mul]
      omega
    · rfl
  have h' := h (r+4)
  have h0 := h r
  norm_num [Nat.add_assoc] at h'
  split_ifs at * <;> omega

lemma mixed (r : ℕ) (hr : 1 ≤ r) :
    a (r+11) + a (r+3) + 2*a (r+4) + 2*N (r+4) =
      a (r+8) + a r + 2*a (r+7) + N (r+8) + N r +
        (if r%2 = 0 then 3 else 0) := by
  rw [addS (r+8),addS (r+4),addS r]
  have := delta r hr
  omega

lemma dbl (r : ℕ) (hr : 1 ≤ r) :
    (a (r+14) : ℤ) - 2*a (r+11) - 2*a (r+10) + a (r+8) + 4*a (r+7)
      + a (r+6) - 2*a (r+4) - 2*a (r+3) + a r =
    if r%2 = 0 then -3 else 3 := by
  have h := mixed r hr
  have h' := mixed (r+3) (by omega)
  rw [addN (r+8),addN (r+4),addN r] at h'
  norm_num [Nat.add_assoc] at h'
  split_ifs at * <;> omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308096.main := by
  have recA (n : ℕ) (hn : 15 < n) :
      (a n : ℤ) = -(a (n-1) : ℤ) + 2*a (n-3) + 4*a (n-4) + 2*a (n-5) - a (n-6) -
      5*a (n-7) - 5*a (n-8) - a (n-9) + 2*a (n-10) + 4*a (n-11) + 2*a (n-12) - a (n-14) - a (n-15) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+15 := ⟨n-15,by omega⟩
    have h := dbl m (by omega)
    have h' := dbl (m+1) (by omega)
    norm_num [Nat.add_assoc,Nat.add_sub_assoc] at h' ⊢
    split_ifs at * <;> omega
  refine ⟨?_,recA⟩
  rw [show ((1-X)^4*(1+X)^3*(1+X^2)^2*(1+X+X^2)^2 : ℚ⟦X⟧) =
    1+X-2*X^3-4*X^4-2*X^5+X^6+5*X^7+5*X^8+X^9-2*X^10-4*X^11-2*X^12+X^14+X^15 by ring]
  have vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧
      a 4 = 0 ∧ a 5 = 2 ∧ a 6 = 2 ∧ a 7 = 5 ∧
      a 8 = 3 ∧ a 9 = 10 ∧ a 10 = 7 ∧ a 11 = 16 ∧
      a 12 = 13 ∧ a 13 = 24 ∧ a 14 = 20 ∧ a 15 = 38 := by decide +kernel
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15⟩ := vals
  ext (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,
      pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat C]
    <;> try norm_num
  have e := recA (m+16) (by omega)
  qify at e
  norm_num [Nat.add_sub_assoc] at e
  linarith only [e]
