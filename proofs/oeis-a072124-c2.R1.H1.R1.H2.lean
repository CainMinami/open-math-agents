import OMAReductions.R_oeis_a072124_c2_R1_H1_R1

-- Step oeis-a072124-c2.R1.H1.R1.H2. Reduction oeis-a072124-c2.R1.H1.R1 by @ckpxgfnksd-max,
-- parent reduction oeis-a072124-c2.R1 by @adavidzh.
-- Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Finite check: for every even k with 66 < k < 1600 the digit one occurs a number of times
-- different from 84 in k! / 10^(k/5). The digit count is computed by a verified function and
-- the 767 cases are checked by the kernel in 16 blocks of 100 consecutive k.

namespace OMA.A072124c2H2

/-- Number of decimal digits equal to one of `n`, with fuel `f` (exact when `n < 10^f`). -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => if n = 0 then 0 else (if n % 10 = 1 then 1 else 0) + ones f (n / 10)

/-- The same count, processing blocks of 100 digits (exact when `n < 10^(100 f)`). -/
def big : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => if n = 0 then 0 else ones 100 (n % 10 ^ 100) + big f (n / 10 ^ 100)

/-- Size bound used by the check. -/
def B : ℕ := 10 ^ (100 * 45)

/-- The per-`k` check, with `x = k! / 10^(k/5)`. -/
def good (k x : ℕ) : Bool :=
  k % 2 != 0 || k ≤ 66 || (decide (x < B) && big 45 x != 84)

/-- Walk `k, k+1, ...` for `j` steps, carrying `fk = k!`. -/
def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, k, fk => good k (fk / 10 ^ (k / 5)) && loop j (k + 1) (fk * (k + 1))

theorem ones_eq : ∀ f n, n < 10 ^ f → ones f n = (Nat.digits 10 n).count 1 := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [ones]
  | succ f ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [ones]
    · have h10 : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; linarith
      rw [ones, if_neg hpos.ne', ih _ h10, Nat.digits_def' (by norm_num) hpos, List.count_cons]
      split_ifs <;> simp_all <;> omega

theorem count_split (a b m : ℕ) (ha : a < 10 ^ m) :
    (Nat.digits 10 (a + 10 ^ m * b)).count 1
      = (Nat.digits 10 a).count 1 + (Nat.digits 10 b).count 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hlen : (Nat.digits 10 a).length ≤ m := (Nat.digits_length_le_iff (by norm_num) a).2 ha
    have h := Nat.digits_append_zeroes_append_digits (b := 10)
      (k := m - (Nat.digits 10 a).length) (m := b) (n := a) (by norm_num) hb
    rw [Nat.add_sub_of_le hlen] at h
    rw [← h, List.count_append, List.count_append, List.count_replicate]
    simp

theorem big_eq : ∀ f n, n < 10 ^ (100 * f) → big f n = (Nat.digits 10 n).count 1 := by
  intro f
  induction f with
  | zero => intro n hn; simp at hn; subst hn; simp [big]
  | succ f ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [big]
    · have hlt : n / 10 ^ 100 < 10 ^ (100 * f) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc n < 10 ^ (100 * (f + 1)) := hn
          _ = 10 ^ (100 * f) * 10 ^ 100 := by rw [← pow_add]; congr 1
      rw [big, if_neg hpos.ne', ones_eq 100 _ (Nat.mod_lt _ (by positivity)), ih _ hlt]
      conv_rhs => rw [← Nat.mod_add_div n (10 ^ 100)]
      rw [count_split _ _ _ (Nat.mod_lt _ (by positivity))]

theorem loop_spec : ∀ j k, loop j k k.factorial = true → ∀ i, k ≤ i → i < k + j →
    good i (i.factorial / 10 ^ (i / 5)) = true := by
  intro j
  induction j with
  | zero => intro k _ i h1 h2; omega
  | succ j ih =>
    intro k h i h1 h2
    rw [loop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · have hf : k.factorial * (k + 1) = (k + 1).factorial := by
        rw [Nat.factorial_succ, mul_comm]
      rw [hf] at h
      exact ih (k + 1) h.2 i (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem L0 : loop 100 (100 * 0) (Nat.factorial (100 * 0)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L1 : loop 100 (100 * 1) (Nat.factorial (100 * 1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L2 : loop 100 (100 * 2) (Nat.factorial (100 * 2)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L3 : loop 100 (100 * 3) (Nat.factorial (100 * 3)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L4 : loop 100 (100 * 4) (Nat.factorial (100 * 4)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L5 : loop 100 (100 * 5) (Nat.factorial (100 * 5)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L6 : loop 100 (100 * 6) (Nat.factorial (100 * 6)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L7 : loop 100 (100 * 7) (Nat.factorial (100 * 7)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L8 : loop 100 (100 * 8) (Nat.factorial (100 * 8)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L9 : loop 100 (100 * 9) (Nat.factorial (100 * 9)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L10 : loop 100 (100 * 10) (Nat.factorial (100 * 10)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L11 : loop 100 (100 * 11) (Nat.factorial (100 * 11)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L12 : loop 100 (100 * 12) (Nat.factorial (100 * 12)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L13 : loop 100 (100 * 13) (Nat.factorial (100 * 13)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L14 : loop 100 (100 * 14) (Nat.factorial (100 * 14)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem L15 : loop 100 (100 * 15) (Nat.factorial (100 * 15)) = true := by
  decide +kernel

theorem all_chunks (c : ℕ) (hc : c < 16) :
    loop 100 (100 * c) (Nat.factorial (100 * c)) = true := by
  interval_cases c
  exacts [L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15]

end OMA.A072124c2H2

theorem OMA.solution : OMA.R_oeis_a072124_c2_R1_H1_R1.H2 := by
  intro k he hlo hhi
  have hc : k / 100 < 16 := by omega
  have h := OMA.A072124c2H2.loop_spec 100 (100 * (k / 100))
    (OMA.A072124c2H2.all_chunks _ hc) k (by omega) (by omega)
  simp only [OMA.A072124c2H2.good, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨hlt, hne⟩
  · exact absurd he h
  · omega
  · have hlt' : k.factorial / 10 ^ (k / 5) < 10 ^ (100 * 45) := hlt
    rwa [OMA.A072124c2H2.big_eq 45 _ hlt'] at hne
