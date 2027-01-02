import OMAStatements.S_oeis_a202457

namespace OMA.S_oeis_a202457

open PowerSeries Finset
open List (ofFn ofFn_succ map_ofFn)

abbrev K := Fin 11
abbrev B6 := Fin 6 → Bool

/-- The 11 good rows. -/
def R (i : K) (j : Fin 6) : Bool :=
  ((![0,1,2,3,4,5,6,7,15,31,63] : K → ℕ) i).testBit (5-j.val)

lemma rowR : ∀ r : B6, windowsOK (ofFn r) = true ↔ ∃ c, R c = r := by
  decide +kernel

lemma R_inj : Function.Injective R := by
  decide +kernel

/-- The column condition on four consecutive rows. -/
def step4 (r0 r1 r2 r3 : B6) : Bool :=
  decide (∀ j, win (r0 j) (r1 j) (r2 j) ≤ win (r1 j) (r2 j) (r3 j))

/-- The column condition along a list of rows. -/
def chain : List B6 → Bool
  | r0 :: r1 :: r2 :: r3 :: rest => step4 r0 r1 r2 r3 && chain (r1 :: r2 :: r3 :: rest)
  | _ => true

lemma windows_map : ∀ l : List B6,
    (∀ j, windowsOK (l.map λ r ↦ r j) = true) ↔ chain l = true
  | r0 :: r1 :: r2 :: r3 :: rest => by
    have ih := windows_map (r1 :: r2 :: r3 :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [windowsOK, chain, step4, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [← ih,forall_and]
  | [] | [_] | [_, _] | [_, _, _] => by simp [windowsOK, chain]

lemma good_iff {r : ℕ} (x : Fin r → B6) :
    good x = true ↔ (∀ i, ∃ c, R c = x i) ∧ chain (ofFn x) = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, ← windows_map, map_ofFn, rowR, Function.comp_def]

/-- The column condition on codes of rows. -/
def step4C (a b c d : K) : Bool := step4 (R a) (R b) (R c) (R d)

/-- The column condition along a list of codes. -/
def chainC : List K → Bool
  | a :: b :: c :: d :: rest => step4C a b c d && chainC (b :: c :: d :: rest)
  | _ => true

lemma chain_map : ∀ l : List K, chain (l.map R) = chainC l
  | a :: b :: c :: d :: rest => by
    simp only [List.map_cons, chain, chainC, step4C]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, chain_map (b :: c :: d :: rest)]
  | [] | [_] | [_, _] | [_, _, _] => rfl

/-- The count over codes of rows. -/
lemma a_codes (n : ℕ) :
    a n = (univ.filter λ y : Fin (n + 2) → K => chainC (ofFn y) = true).card := by
  symm
  unfold a
  apply card_bij (λ y _ ↦ λ i ↦ R (y i))
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [good_iff]
    refine ⟨λ i ↦ ⟨y i, rfl⟩, ?_⟩
    rw [show ofFn (λ i ↦ R (y i)) = (ofFn y).map R by rw [map_ofFn]; rfl, chain_map]
    exact hy
  · intro y₁ _ y₂ _ h
    funext i
    exact R_inj (congrFun h i)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [good_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    choose y hy using h1
    refine ⟨y, ?_, funext hy⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← chain_map, show (ofFn y).map R = ofFn x by rw [map_ofFn]; exact congrArg _ (funext hy)]
    exact h2

lemma sum_cons (m : ℕ) (f : List K → ℕ) :
    ∑ x : Fin (m + 1) → K, f (ofFn x) = ∑ c : K, ∑ y : Fin m → K, f (c :: ofFn y) := by
  rw [← (Fin.consEquiv λ _ ↦ K).sum_comp, Fintype.sum_prod_type]
  simp [ofFn_succ]

/-- A window comparison: the first bit forces the other three. -/
lemma win_le (b0 b1 b2 b3 : Bool) :
    win b0 b1 b2 ≤ win b1 b2 b3 ↔ (b0 = true → b1 = true ∧ b2 = true ∧ b3 = true) := by
  revert b0 b1 b2 b3
  decide

/-- The 1-set of row a lies in that of row b. -/
def subT (a b : K) : Bool := decide (∀ j, R a j = true → R b j = true)

lemma step4C_eq (a b c d : K) : step4C a b c d = (subT a b && subT a c && subT a d) := by
  unfold subT
  unfold step4C step4
  simp only [win_le]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨λ j hj ↦ (h j hj).1, λ j hj ↦ (h j hj).2.1⟩, λ j hj ↦ (h j hj).2.2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ j hj
    exact ⟨h1 j hj, h2 j hj, h3 j hj⟩

lemma sub_trans {a b c : K} (u : subT a b) (v : subT b c) : subT a c := by
  simp only [subT,decide_eq_true_eq] at *
  exact λ j h ↦ v j (u j h)

/-- Once a fourth later row exists, the comparison against the next row
and validity of the tail imply the remaining two comparisons by transitivity. -/
lemma peel (a b c d e : K) (l : List K) :
    chainC (a :: b :: c :: d :: e :: l) = (subT a b && chainC (b :: c :: d :: e :: l)) := by
  rw [chainC, chainC,step4C_eq,step4C_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  grind [sub_trans]

/-- For a fixed first row, the last three rows are independent at the base case. -/
def W : ℕ → K → ℕ
  | 0, a => (∑ b, if subT a b then 1 else 0)^3
  | m+1, a => ∑ b, if subT a b then W m b else 0

lemma W_step (m : ℕ) (a : K) :
    W (m+1) a = ∑ b, if subT a b then W m b else 0 := by rw [W]

lemma W_count (m : ℕ) (a : K) :
    (∑ x : Fin (m+3) → K, if chainC (a :: ofFn x) then 1 else 0) = W m a := by
  induction m generalizing a with
  | zero =>
    rw [sum_cons 2 (λ l ↦ if chainC (a :: l) then 1 else 0), W, pow_succ,pow_two,
      mul_assoc, sum_mul]
    apply sum_congr rfl
    intro b _
    rw [sum_cons 1 (λ l ↦ if chainC (a :: b :: l) then 1 else 0)]
    by_cases u : subT a b
    · rw [if_pos u,one_mul,sum_mul]
      apply sum_congr rfl
      intro c _
      rw [sum_cons 0 (λ l ↦ if chainC (a :: b :: c :: l) then 1 else 0)]
      by_cases v : subT a c <;> simp [chainC,step4C_eq,u,v]
    · simp [ofFn_succ,chainC,step4C_eq,u]
  | succ m ih =>
    rw [sum_cons (m+3) (λ l ↦ if chainC (a :: l) then 1 else 0), W]
    apply sum_congr rfl
    intro b _
    rw [← ih b]
    by_cases u : subT a b
    · rw [if_pos u]
      apply sum_congr rfl
      intro x _
      simp only [ofFn_succ, peel,u,Bool.true_and]
    · simp [ofFn_succ,peel,u]

def T : ℕ → ℕ
  | 0 => 1331
  | m+1 => ∑ a, W m a

lemma a_T (m : ℕ) : a (m + 1) = T m := by
  rw [a_codes, card_filter]
  cases m with
  | zero => simp [T,ofFn_succ,chainC]
  | succ m =>
    rw [sum_cons (m+3) (λ l ↦ if chainC l then 1 else 0), T]
    exact sum_congr rfl (λ a _ ↦ W_count m a)

set_option maxHeartbeats 1800000 in
lemma W_rec (m : ℕ) : ∀ a : K, (W (m + 7) a : ℤ) = 7 * W (m + 6) a - 21 * W (m + 5) a + 35 * W (m + 4) a - 35 * W (m + 3) a + 21 * W (m + 2) a - 7 * W (m + 1) a + W m a := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    intro a
    rw [W_step (m + 7) a, W_step (m + 6) a, W_step (m + 5) a, W_step (m + 4) a, W_step (m + 3) a, W_step (m + 2) a, W_step (m + 1) a, W_step m a]
    push_cast
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl (λ b _ ↦ ?_)
    split_ifs
    · exact ih b
    · simp

set_option maxHeartbeats 1800000 in
lemma T_vals : T 0 = 1331 ∧ T 1 = 2835 ∧ T 2 = 5735 ∧ T 3 = 10918 ∧ T 4 = 19614 ∧ T 5 = 33468 ∧ T 6 = 54618 ∧ T 7 = 85779 := by decide +kernel

lemma T_rec (m : ℕ) : (T (m + 7) : ℤ) = 7 * T (m + 6) - 21 * T (m + 5) + 35 * T (m + 4) - 35 * T (m + 3) + 21 * T (m + 2) - 7 * T (m + 1) + T m := by
  cases m with
  | zero => simp [T_vals]
  | succ m =>
    simp only [T]
    push_cast
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (λ a _ ↦ W_rec m a)

end OMA.S_oeis_a202457

set_option maxHeartbeats 600000 in
open PowerSeries OMA.S_oeis_a202457 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202457.main := by
  have recn (n : ℕ) (hn : 7 < n) : (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n -
    3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have e := T_rec m
    simp only [← a_T] at e
    exact e
  refine ⟨recn, ?_⟩
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,coeff_X,coeff_mk]
  rcases Nat.lt_or_ge n 8 with h|h
  · have vals : a 1 = 1331 ∧ a 2 = 2835 ∧ a 3 = 5735 ∧ a 4 = 10918 ∧ a 5 = 19614 ∧ a 6 = 33468 ∧ a 7 = 54618 := by
      simp only [a_T, T_vals, and_self]
    interval_cases n <;> simp [vals]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X,coeff_mk,if_neg,if_pos]
    rw [← show m+8-1=m+7 by rfl]
    linear_combination recn (m+8) (by omega)
