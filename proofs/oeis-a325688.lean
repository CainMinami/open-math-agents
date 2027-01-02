import OMAStatements.S_oeis_a325688

namespace OMA.A325688Proof

open Finset OMA.S_oeis_a325688

lemma cond_iff (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∀ u ∈ consecutive x y z, ∀ v ∈ consecutive x y z, u.sum = v.sum → u = v) ↔
      (x ≠ y + z ∧ z ≠ x + y ∧ (x = z → x = y)) := by
  simp only [consecutive, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.sum_cons, List.sum_nil, add_zero, List.cons.injEq, and_true, reduceCtorEq]
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact (h.1.2.2.2.2.1 e).2
    · exact (h.2.2.1.2.2.2.1 e).2
    · have := h.2.2.2.2.1.2.2.2.2.1; omega
  · rintro ⟨h1, h2, h3⟩
    repeat' apply And.intro
    all_goals intro h; omega

lemma a_eq (n : ℕ) : a n = ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t =>
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      (t.1 ≠ t.2.1 + t.2.2 ∧ t.2.2 ≠ t.1 + t.2.1 ∧ (t.1 = t.2.2 → t.1 = t.2.1))).card := by
  unfold a
  apply congrArg card
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  by_cases p : 0 < x ∧ 0 < y ∧ 0 < z
  · rw [cond_iff x y z p.1 p.2.1 p.2.2]
    omega
  · omega

lemma a_sum (n : ℕ) : a n = ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    if 0 < x ∧ 0 < y ∧ x + y < n ∧ 2 * x ≠ n ∧ n ≠ 2 * (x + y) ∧ (2 * x + y = n → x = y)
    then 1 else 0 := by
  rw [a_eq, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (n - x - y)]
  · dsimp only
    split_ifs <;> omega
  · intro z _ hz
    rw [if_neg]
    dsimp only
    omega
  · intro h
    exfalso
    exact h (by simp; omega)

lemma inner_Ioo (n m : ℕ) (h : m ≤ n + 1) :
    ∑ y ∈ range (n+1), (if 0 < y ∧ y < m then 1 else 0) = m - 1 := by
  rw [sum_boole]
  have : (range (n+1)).filter (fun y => 0 < y ∧ y < m) = Ioo 0 m := by
    ext y; simp; omega
  rw [this, Nat.card_Ioo]
  simp

def T (n : ℕ) : ℕ := ∑ x ∈ range (n+1), if 0 < x ∧ x < n then n - x - 1 else 0

lemma T_succ (n : ℕ) : T (n + 1) = T n + (n - 1) := by
  unfold T
  rw [sum_range_succ, if_neg (by omega), add_zero]
  rw [← inner_Ioo n n (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

lemma T_eq (n : ℕ) : 2 * T n + 3 * n = n * n + 2 * (if n = 0 then 0 else 1) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T_succ]
    rcases n with _ | n
    · simp [T]
    · simp at ih ⊢
      nlinarith [ih]

def E (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 - 1 else 0
def F (n : ℕ) : ℕ := (n - 1) / 2 - (if n % 3 = 0 ∧ 0 < n then 1 else 0)

lemma S1 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if 0 < x ∧ 0 < y ∧ x + y < n then 1 else 0) = T n := by
  unfold T
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < x ∧ x < n
  · rw [if_pos hx, ← inner_Ioo n (n - x) (by omega)]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  · rw [if_neg hx]
    apply sum_eq_zero
    intro y _
    rw [if_neg]
    omega

lemma S2 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x = n then 1 else 0) = E n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x = n then 1 else 0)) =
      if 0 < x ∧ x < n ∧ 2 * x = n then n - x - 1 else 0 := by
    intro x _
    by_cases hx : 0 < x ∧ x < n ∧ 2 * x = n
    · rw [if_pos hx, ← inner_Ioo n (n - x) (by omega)]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> omega
    · rw [if_neg hx]
      apply sum_eq_zero
      intro y _
      rw [if_neg]
      omega
  rw [sum_congr rfl h1, sum_eq_single (n / 2)]
  · unfold E; split_ifs <;> omega
  · intro b _ hb; rw [if_neg]; omega
  · intro h; exfalso; exact h (by simp; omega)

lemma S3 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ n = 2 * (x + y) then 1 else 0) = E n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ n = 2 * (x + y) then 1 else 0)) =
      if 0 < x ∧ x < n / 2 ∧ n % 2 = 0 then 1 else 0 := by
    intro x _
    rw [sum_eq_single (n / 2 - x)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp; omega)
  rw [sum_congr rfl h1]
  unfold E
  split_ifs with h
  · rw [← inner_Ioo n (n / 2) (by omega)]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  · apply sum_eq_zero
    intro y _
    rw [if_neg]
    omega

lemma S4 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x + y = n ∧ x ≠ y then 1 else 0) = F n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x + y = n ∧ x ≠ y then 1 else 0)) =
      if 0 < x ∧ 2 * x < n ∧ 3 * x ≠ n then 1 else 0 := by
    intro x _
    rw [sum_eq_single (n - 2 * x)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp)
  rw [sum_congr rfl h1]
  have h2 : ∑ x ∈ range (n+1), (if 0 < x ∧ 2 * x < n ∧ 3 * x ≠ n then 1 else 0) +
      ∑ x ∈ range (n+1), (if 0 < x ∧ 3 * x = n then 1 else 0) = (n + 1) / 2 - 1 := by
    rw [← sum_add_distrib, ← inner_Ioo n ((n + 1) / 2) (by omega)]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  have h3 : ∑ x ∈ range (n+1), (if 0 < x ∧ 3 * x = n then 1 else 0) =
      if n % 3 = 0 ∧ 0 < n then 1 else 0 := by
    rw [sum_eq_single (n / 3)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp; omega)
  unfold F
  rw [h3] at h2
  split_ifs at h2 ⊢ <;> omega

lemma closed (n : ℕ) : T n = a n + 2 * E n + F n := by
  -- The three exceptional conditions are mutually exclusive.
  rw [two_mul,← S1,a_sum]
  nth_rw 1 [← S2]
  rw [← S3,← S4]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> omega

lemma a_val (n : ℕ) (hn : 1 ≤ n) : 2 * a n + 4 * E n + 2 * F n + 3 * n = n * n + 2 := by
  have h1 := closed n
  have t1 := T_eq n
  rw [if_neg (by omega)] at t1
  omega

end OMA.A325688Proof

open OMA.A325688Proof OMA.S_oeis_a325688 PowerSeries

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a325688.main := by
  have hrec (n : ℕ) (hn : 7 < n) :
      (a n : ℤ) = 2*a (n-2)+a (n-3)-a (n-4)-2*a (n-5)+a (n-7) := by
    obtain ⟨m,rfl⟩ : ∃ m,n=m+8 := ⟨n-8,by omega⟩
    -- The same difference operator annihilates the two correction terms.
    have e : E (m+8)+E (m+4)+2*E (m+3) = 2*E (m+6)+E (m+5)+E (m+1) := by
      unfold E; split_ifs <;> omega
    have f : F (m+8)+F (m+4)+2*F (m+3) = 2*F (m+6)+F (m+5)+F (m+1) := by
      unfold F; rcases Nat.mod_two_eq_zero_or_one m with h|h <;> split_ifs <;> omega
    simp (disch := omega) only [Nat.add_sub_assoc,Nat.reduceSub]
    suffices a (m+8)+a (m+4)+2*a (m+3) = 2*a (m+6)+a (m+5)+a (m+1) by omega
    nlinarith only [e,f,a_val (m+8) (by omega),a_val (m+6) (by omega),a_val (m+5) (by omega),
      a_val (m+4) (by omega),a_val (m+3) (by omega),a_val (m+1) (by omega)]
  refine ⟨?_,hrec⟩
  set S := mk _
  rw [show S*((1-X)^3*(1+X)^2*(1+X+X^2)) =
      S-C 2*(S*X^2)-S*X^3+S*X^4+C 2*(S*X^5)-S*X^7 by rw [map_ofNat];ring,
    show (X^3*(1+2*X^2+4*X^3+5*X^4) : ℤ⟦X⟧) =
      X^3+C 2*X^5+C 4*X^6+C 5*X^7 by simp only [map_ofNat];ring]
  ext n
  simp only [S,map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_mk,coeff_C,coeff_X_pow]
  by_cases h : 7 < n
  · simp (disch := omega) only [if_pos,if_neg]
    linarith [hrec n h]
  · interval_cases n <;> norm_num <;> decide +kernel
