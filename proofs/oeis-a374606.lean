import OMAStatements.S_oeis_a374606

-- Problem: A374606: a(n) = Sum_{k = 0..n} binomial(n, k)^2*binomial(n+k, k)*binomial(3*n+2*k+1, n).
-- Upstream: formal-conjectures statements/oeis-a374606.lean:0 (declaration OMA.S_oeis_a374606.main)
-- Credit: @Medrov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Sequence and conjecture: Peter Bala, https://oeis.org/A374606.
-- Lean statement: azmiozgen. Proof and specialization: Medrov using Codex.
-- Sources of the two classical transformations proved here: Euler, NIST DLMF
-- https://dlmf.nist.gov/15.8.E1 and F. J. W. Whipple, https://dlmf.nist.gov/16.4.E14.

section

open Finset Nat OMA.S_oeis_a374606

def rise (x : ℚ) (k : ℕ) : ℚ := ∏ u ∈ range k, (x+u)

lemma rise_succ (x : ℚ) (k : ℕ) : rise x (k+1) = rise x k * (x+k) := prod_range_succ _ _

lemma rise_shift (x : ℚ) (k : ℕ) : x * rise (x+1) k = rise x k * (x+k) := by
  rw [← rise_succ]
  simp [rise, prod_range_succ', add_comm, add_left_comm, mul_comm]

lemma rise_nat (a k : ℕ) {x : ℚ} (h : x = a+1) : rise x k = (a+k)! / a ! := by
  rw [h, ← factorial_mul_ascFactorial]
  simp [rise, ascFactorial_eq_prod_range, factorial_ne_zero]

lemma rise_one (k : ℕ) : rise 1 k = k ! := by
  rw [rise_nat 0 k] <;> simp

lemma rise_neg (n k : ℕ) : rise (-n) k = (-1)^k * n.descFactorial k := by
  rw [← descPochhammer_eval_eq_descFactorial ℚ, descPochhammer_eval_eq_prod_range]
  simpa [rise, neg_add_eq_sub] using prod_neg (s := range k) fun j => (n:ℚ) - j

def H (a b d : ℚ) (k : ℕ) : ℚ := rise a k * rise b k / rise d k

lemma H_step (a b d : ℚ) (hd : 0 < d) (k : ℕ) :
    H a b d (k+1) = (k+a)*H a b d k + (b-d)*(a/d*H (a+1) b (d+1) k) := by
  have : d+k ≠ 0 := by positivity
  rw [H, H, H, _root_.div_mul_div_comm, ← mul_assoc a, rise_shift, rise_shift, rise_succ, rise_succ, rise_succ]
  field_simp
  ring

def E (a b d : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m+1), (m.choose j : ℚ) * (H a b d j * rise (d-a-b) (m-j))

lemma E_value (a b d : ℚ) (hd : 0 < d) (m : ℕ) : E a b d m = H (d-b) (d-a) d m := by
  induction m generalizing a b d with
  | zero => simp [E, H, rise]
  | succ m ih =>
    have : E a b d (m+1) = (m+d-b)*E a b d m + a*(b-d)/d*E (a+1) b (d+1) m := by
      simp only [E]
      rw [sum_choose_succ_mul fun i j => H a b d i * rise (d-a-b) j, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range_succ_iff.1 hj
      rw [Nat.sub_add_comm hj, rise_succ, H_step _ _ _ hd, show d+1-(a+1)-b = d-a-b by ring]
      push_cast [hj]
      ring
    rw [this, ih _ _ _ hd, ih _ _ _ (by positivity), H_step _ _ _ hd, add_sub_right_comm d 1,
      add_sub_add_right_eq_sub]
    ring

lemma square_convolution (n m : ℕ) :
    ∑ i ∈ range (m+1), (n.choose i : ℚ)^2 * (rise (2*n+1) (m-i) / (m-i)!) = ((n+m).choose n : ℚ)^2 := by
  have he := E_value (-n) (-n) 1 one_pos m
  rw [E, H, show (1:ℚ)- -n- -n = 2*n+1 by ring, rise_nat n m (show (1:ℚ)- -n = n+1 by ring),
    rise_one] at he
  have key : ∀ i ∈ range (m+1), (m.choose i : ℚ) * (H (-n) (-n) 1 i * rise (2*n+1) (m-i)) =
      m ! * ((n.choose i : ℚ)^2 * (rise (2*n+1) (m-i) / (m-i)!)) := by
    intro i hi
    have hi := mem_range_succ_iff.1 hi
    rw [H, rise_neg, rise_one, descFactorial_eq_factorial_mul_choose, cast_choose ℚ hi,
      mul_mul_mul_comm, ← mul_pow]
    norm_num
    field_simp
  rw [sum_congr rfl key, ← mul_sum] at he
  refine mul_left_cancel₀ (show (m ! : ℚ) ≠ 0 by positivity) (he.trans ?_)
  rw [cast_add_choose]
  field_simp

lemma sears (n : ℕ) (b c d : ℚ) (hd : 0 < d) (hbal : b+c-d = 2*n+1) :
    ∑ j ∈ range (n+1), (n.choose j : ℚ)^2 * H b c d j / j ! =
    ∑ j ∈ range (n+1), ((2*n-j).choose n : ℚ)^2 * H (d-c) (d-b) d j / j ! := by
  let u (k i : ℕ) :=
    (n.choose (k+i) : ℚ)^2 * H (d-c) (d-b) d k * rise (2*n+1) i * ((k+i).choose k / (k+i)!)
  have expn (j : ℕ) : (n.choose j : ℚ)^2 * H b c d j / j ! = ∑ k ∈ range (j+1), u k (j-k) := by
    have he := E_value (d-c) (d-b) d hd j
    rw [E, show d-(d-c)-(d-b) = 2*n+1 by linarith, sub_sub_cancel, sub_sub_cancel] at he
    rw [← he, mul_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    simp only [u, Nat.add_sub_of_le (mem_range_succ_iff.1 hk)]
    ring
  simp_rw [expn]
  rw [sum_range_diag_flip _ u]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range_succ_iff.1 hk
  rw [← sum_range_reflect, show 2*n-k = n+(n-k) by omega,
    ← square_convolution n (n-k), sum_mul, sum_div, show n+1-k = n-k+1 by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range_succ_iff.1 hi
  simp only [u, Nat.add_sub_cancel]
  rw [show k+(n-k-i) = n-i by omega, choose_symm (by omega), cast_choose ℚ (show k ≤ n-i by omega),
    show n-i-k = n-k-i by omega]
  field_simp

lemma bridge_double (x : ℚ) (k : ℕ) : rise x (2*k) = 4^k * (rise (x/2) k * rise ((x+1)/2) k) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [mul_add_one, rise_succ, rise_succ, ih, rise_succ (x/2), rise_succ ((x+1)/2), pow_succ]
    push_cast
    ring

lemma middle (n k : ℕ) (x : ℚ) :
    H (x/2) ((x+1)/2) ((2*n+3)/2) k / k ! = rise x (2*k) / rise (2*n+2) (2*k) * (n+k).choose k := by
  have : 0 < rise ((2*n+3)/2) k := prod_pos fun _ _ => by positivity
  have := this.ne'
  rw [H, bridge_double x, bridge_double (2*n+2), show (2*(n:ℚ)+2)/2 = n+1 by ring,
    show (2*(n:ℚ)+2+1)/2 = (2*n+3)/2 by ring, rise_nat n k rfl, cast_choose ℚ (Nat.le_add_left k n),
    Nat.add_sub_cancel]
  field_simp

lemma transform (n : ℕ) :
    a n = ∑ k ∈ range (n/2+1), (2*n-k).choose n ^ 2 * (3*n+1).choose (n-2*k) * (n+k).choose k := by
  have he := congrArg (((3*n+1).choose n : ℚ) * ·)
    (sears n ((3*n+2)/2) ((3*n+2+1)/2) ((2*n+3)/2) (by positivity) (by ring))
  simp only [show (2*(n:ℚ)+3)/2-(3*n+2+1)/2 = -n/2 by ring,
    show (2*(n:ℚ)+3)/2-(3*n+2)/2 = (-n+1)/2 by ring, mul_div_assoc, middle, mul_sum] at he
  rw [a, ← Nat.cast_inj (R := ℚ),
    show range (n/2+1) = (range (n+1)).filter (2*· ≤ n) by ext; simp; omega, sum_filter]
  push_cast
  refine (sum_congr rfl fun k _ => ?_).trans (he.trans (sum_congr rfl fun k _ => ?_))
  · rw [rise_nat (3*n+1) _ (by push_cast; ring), rise_nat (2*n+1) _ (by push_cast; ring),
      cast_choose ℚ (show n ≤ 3*n+1 by omega), cast_choose ℚ (show n ≤ 3*n+2*k+1 by omega),
      show 3*n+1-n = 2*n+1 by omega, show 3*n+2*k+1-n = 2*n+1+2*k by omega,
      show 3*n+2*k+1 = 3*n+1+2*k by omega]
    field_simp
  · split_ifs with hk
    · rw [rise_neg, (even_two_mul k).neg_one_pow, rise_nat (2*n+1) _ (by push_cast; ring),
        cast_choose ℚ (show n ≤ 3*n+1 by omega), cast_choose ℚ (show n-2*k ≤ 3*n+1 by omega),
        show 3*n+1-n = 2*n+1 by omega, show 3*n+1-(n-2*k) = 2*n+1+2*k by omega,
        ← factorial_mul_descFactorial hk]
      push_cast
      field_simp [(descFactorial_pos.2 hk).ne']
    · simp [rise_neg, descFactorial_of_lt (show n < 2*k by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a374606.main := by
  intro p n hp h _
  have := hp.two_le
  have : n < p := by omega
  have : 2*p ≤ 3*n+1 := by rcases jacobiSym.trichotomy p 3 with h'|h'|h' <;> omega
  rw [transform]
  refine dvd_sum fun k hk => ?_
  have := mem_range_succ_iff.1 hk
  rw [pow_succ, mul_assoc]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (hp.dvd_choose (by omega) (by omega) (by omega)) 2)
    (hp.dvd_mul.2 ?_)
  by_cases h : p ≤ n+k
  · exact .inr (hp.dvd_choose (by omega) (by omega) h)
  have : Fact p.Prime := ⟨hp⟩
  have hm : (3*n+1) % p < n-2*k := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine .inl (Nat.modEq_zero_iff_dvd.1 (Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_))
  rw [Nat.mod_eq_of_lt (show n-2*k < p by omega), Nat.choose_eq_zero_of_lt hm, zero_mul]

end
