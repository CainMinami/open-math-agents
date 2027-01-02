import OMAStatements.S_oeis_a001700_c2

-- Problem: A001700 (edition with both conjectures): the ₂F₁ value and Kurkov's binary sum
-- Upstream: open-math-agents statements/oeis-a001700-c2.lean (declaration OMA.S_oeis_a001700_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1 (a WZ pair). With t(n,k) the k-th term of ₂F₁(1/2, -n; 2; 1) and
G(n,k) = -2k(k+1)/(n+1) · t(n+1,k), one has 2(n+2) t(n+1,k) - (2n+3) t(n,k) = G(n,k+1) - G(n,k)
(`wz`, from the Pochhammer step relations). Summing over k ≤ n+1 (t(n,k) = 0 for k > n)
telescopes to 2(n+2) hyp(n+1) = (2n+3) hyp(n), the same recurrence as C(2n+1,n+1)/4^n.

Part 2. For j < 2^n, 2^n + j has n+1 binary digits and one more 1 than j (`len`, `cnt`). Splitting
by the last binary digit, ∑_{j<2^n} g(ones(j)) = ∑_i C(n,i) g(i) (`count_sum`, with Pascal's rule).
So the sum is ∑_i C(n,i) C(n+1,i+1), which is C(2n+1,n) by Vandermonde.
-/

namespace P1700
open OMA.S_oeis_a001700_c2 Finset Polynomial

noncomputable def t (n k : ℕ) : ℚ :=
  (ascPochhammer ℚ k).eval (1 / 2) * (ascPochhammer ℚ k).eval (-(n : ℚ)) /
    ((ascPochhammer ℚ k).eval 2 * (k.factorial : ℚ))

theorem tz {n k : ℕ} (h : n < k) : t n k = 0 := by
  unfold t; rw [ascPochhammer_eval_neg_coe_nat_of_lt h]; simp

theorem hypN (n : ℕ) : ∀ N, n + 1 ≤ N → hyp n = ∑ k ∈ range N, t n k := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; rfl
    · rw [sum_range_succ, ← ih (by omega), tz (by omega), add_zero]

theorem succ_left_eval (k : ℕ) (x : ℚ) :
    (ascPochhammer ℚ (k + 1)).eval x = x * (ascPochhammer ℚ k).eval (x + 1) := by
  rw [ascPochhammer_succ_left]; simp [eval_comp]

noncomputable def G (n k : ℕ) : ℚ := -2 * k * (k + 1) / (n + 1) * t (n + 1) k

theorem wz (n k : ℕ) :
    2 * (n + 2) * t (n + 1) k - (2 * n + 3) * t n k = G n (k + 1) - G n k := by
  unfold G t
  set x : ℚ := -((n + 1 : ℕ) : ℚ) with hx
  have hx1 : -(n : ℚ) = x + 1 := by rw [hx]; push_cast; ring
  rw [hx1]
  have hq := succ_left_eval k x
  rw [ascPochhammer_succ_eval] at hq
  have hr : (ascPochhammer ℚ k).eval 2 ≠ 0 := (ascPochhammer_pos k 2 (by norm_num)).ne'
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hx0 : x ≠ 0 := by rw [hx]; push_cast; linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
  have hq' : (ascPochhammer ℚ k).eval (x + 1) = (ascPochhammer ℚ k).eval x * (x + k) / x := by
    field_simp; linarith
  rw [hq', ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (2 : ℚ) + k ≠ 0 := by positivity
  have hxv : x = -(n : ℚ) - 1 := by rw [hx]; push_cast; ring
  push_cast
  field_simp
  rw [hxv]
  ring

theorem hrec (n : ℕ) : 2 * (n + 2) * hyp (n + 1) = (2 * n + 3) * hyp n := by
  rw [hypN (n + 1) (n + 2) le_rfl, hypN n (n + 2) (by omega), mul_sum, mul_sum, ← sub_eq_zero,
    ← sum_sub_distrib]
  rw [sum_congr rfl (fun k _ => wz n k), sum_range_sub (G n)]
  unfold G
  rw [tz (show n + 1 < n + 2 by omega)]
  simp

theorem part1 (n : ℕ) : ((Nat.choose (2 * n + 1) (n + 1) : ℕ) : ℚ) = 4 ^ n * hyp n := by
  induction n with
  | zero => simp [hyp]
  | succ n ih =>
    have h1 := Nat.add_one_mul_choose_eq (2 * n + 2) (n + 1)
    have h2 := Nat.add_one_mul_choose_eq (2 * n + 1) n
    have h3 : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) := (Nat.choose_symm_half n).symm
    rw [h3] at h2
    have hr := hrec n
    have e1 : ((2 * n + 3 : ℕ) : ℚ) * ((2 * n + 2).choose (n + 1) : ℕ) =
        ((2 * n + 3).choose (n + 2) : ℕ) * ((n + 2 : ℕ) : ℚ) := by exact_mod_cast h1
    have e2 : ((2 * n + 2 : ℕ) : ℚ) * ((2 * n + 1).choose (n + 1) : ℕ) =
        ((2 * n + 2).choose (n + 1) : ℕ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast h2
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show n + 1 + 1 = n + 2 by ring]
    push_cast at e1 e2 hr ⊢
    have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hc : (((2 * n + 2).choose (n + 1) : ℕ) : ℚ) = 2 * ((2 * n + 1).choose (n + 1) : ℕ) :=
      mul_left_cancel₀ hn1 (by linear_combination -e2)
    have h4 : (((2 * n + 3).choose (n + 2) : ℕ) : ℚ) * (n + 2) =
        2 * (2 * n + 3) * ((2 * n + 1).choose (n + 1) : ℕ) := by
      linear_combination -e1 + (2 * (n : ℚ) + 3) * hc
    apply mul_left_cancel₀ hn2
    linear_combination h4 + 2 * (2 * (n : ℚ) + 3) * ih - 2 * (4 : ℚ) ^ n * hr

/-! Part 2 -/

def c (y : ℕ) : ℕ := (Nat.digits 2 y).count 1

theorem cdig (x b : ℕ) (hb : b < 2) : c (2 * x + b) = c x + b := by
  unfold c
  rcases Nat.eq_zero_or_pos (2 * x + b) with h | h
  · have hx : x = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hx hb0; simp
  · rw [Nat.digits_def' (by norm_num) h, show (2 * x + b) % 2 = b by omega,
      show (2 * x + b) / 2 = x by omega, List.count_cons]
    interval_cases b <;> simp

theorem cdig0 (x : ℕ) : c (2 * x) = c x := by simpa using cdig x 0 (by norm_num)

theorem sum_two_mul (N : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (2 * N), f j = ∑ m ∈ range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

theorem pascal (n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range (n + 1), n.choose i * (g i + g (i + 1)) = ∑ i ∈ range (n + 2), (n + 1).choose i * g i := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul,
    mul_add]
  rw [sum_range_succ (fun i => n.choose (i + 1) * g (i + 1)), Nat.choose_succ_self, zero_mul,
    add_zero]
  have := sum_range_succ' (fun i => n.choose i * g i) n
  simp only [Nat.choose_zero_right, one_mul] at this
  rw [add_assoc, ← this]; ring

theorem count_sum (g : ℕ → ℕ) : ∀ n, ∑ j ∈ range (2 ^ n), g (c j) = ∑ i ∈ range (n + 1), n.choose i * g i := by
  intro n
  induction n generalizing g with
  | zero => simp [c]
  | succ n ih =>
    rw [pow_succ, mul_comm, sum_two_mul]
    simp only [cdig0, cdig _ 1 (by norm_num)]
    rw [sum_add_distrib, ih g, ih (fun i => g (i + 1)), ← sum_add_distrib]
    simp only [← mul_add]
    exact pascal n g

theorem len (n j : ℕ) (hj : j < 2 ^ n) : (Nat.digits 2 (2 ^ n + j)).length = n + 1 := by
  rw [Nat.digits_len 2 _ (by norm_num) (by positivity)]
  congr 1
  rw [Nat.log_eq_iff (by simp)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem cnt : ∀ n j, j < 2 ^ n → c (2 ^ n + j) = c j + 1 := by
  intro n
  induction n with
  | zero => intro j hj; interval_cases j; decide
  | succ n ih =>
    intro j hj
    obtain ⟨m, b, hb, rfl⟩ : ∃ m b, b < 2 ∧ j = 2 * m + b := ⟨j / 2, j % 2, by omega, by omega⟩
    rw [show 2 ^ (n + 1) + (2 * m + b) = 2 * (2 ^ n + m) + b by ring, cdig _ _ hb, cdig _ _ hb,
      ih m (by rw [pow_succ] at hj; omega)]
    ring

theorem part2 (n : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), a178244 k = Nat.choose (2 * n + 1) (n + 1) := by
  rw [sum_Ico_eq_sum_range, show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega]
  have : ∀ j ∈ range (2 ^ n), a178244 (2 ^ n + j) = (fun i => (n + 1).choose (i + 1)) (c j) := by
    intro j hj
    unfold a178244
    rw [len n j (mem_range.1 hj)]
    exact congrArg _ (cnt n j (mem_range.1 hj))
  rw [sum_congr rfl this, count_sum (fun i => (n + 1).choose (i + 1)) n]
  rw [Nat.choose_symm_half, show 2 * n + 1 = n + (n + 1) by ring, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.1 hi
  simp only
  congr 1
  rw [← Nat.choose_symm (show i + 1 ≤ n + 1 by omega)]
  congr 1; omega

end P1700

open OMA.S_oeis_a001700_c2 P1700 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001700_c2.main :=
  ⟨part1, part2⟩
