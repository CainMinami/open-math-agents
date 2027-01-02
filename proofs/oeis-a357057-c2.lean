import OMAStatements.S_oeis_a357057_c2
/-
# Proof sketch (A357057 follows Scheuerle's pattern with `m = 0` from `n = 2`)

Write `A` for A356886 and `P_l = Nat.nth Nat.Prime (l - 1)` for the `l`-th prime (`P_1 = 2`).
For `i` in the row `2^(m-1) < i ≤ 2^m` put `gap i = 2^m - i`; if `gap i ≠ 0` then
`A i = q * A (gap i)` with `q` the least odd prime such that `q * A (gap i)` is not among
`A 1, ..., A (i-1)`.

1. (`parity`, `A_eq_one`, `prime_index`) `A i ≡ i (mod 2)`, `A i = 1` only at `i = 1`, and an
   odd-index term is prime only at `i = 2^m - 1` (its base is `A 1 = 1`).
2. (`A_mersenne`) `A (2^j - 1) = P_j` for `j ≥ 2`: it is the least odd prime not already a term,
   and the earlier odd prime terms are exactly `P_2, ..., P_{j-1}`.
3. (`semi_index`) A term that is a product of two odd primes sits at an index
   `s(n, j) = 2^n - 2^j + 1` with `2 ≤ j < n`; its base is `A (2^j - 1) = P_j`.
   `s(n', j') < s(n, j)` iff `n' < n`, or `n' = n` and `j' > j` (`s_lt`, `lt_s`).
4. Arithmetic. `R m` is the least `k` with `m ≤ k(k+1)/2`. Key fact (`L0`): for `b ≥ 1`,
   `a + R a < b ↔ a + R b ≤ b`; also `R (m + R m) ≤ R m + 1`. Put `r = R (j - 1)` and
   `pi n j = n - r` if `n ≤ j + r`, else `n`.
5. (`semi_value`, strong induction on the index) `A (s(n, j)) = P_{pi n j} * P_j`. At `s(n, j)`,
   `P_j * P_l` is an earlier term iff the pair `{j, l}` was produced earlier: by base `j` itself
   in a row `n' < n`, or by a base `j'` that picked `j`. Using the induction hypothesis and
   the key fact: every `l` with `2 ≤ l < pi n j` is already used (`pi_low`: base `l` at row `j`
   when `l ≤ j - r`; base `j` at row `l + r` when `j - r < l ≤ j`; base `l` at row
   `j + R (l - 1)` when `j < l ≤ j + r`; base `j` at row `l` when `j + r < l`), and `pi n j` is not
   (`pi_strict`, `pi_notb`). The multiplier is pinned down by `pin`.
6. (`a_formula`) `2^n + 1 = s(n + 1, n)` and `pi (n + 1) n = n + 1 - R (n - 1)` for `n ≥ 2`, so
   `a n = A (2^n + 1) / A (2^n - 1) = Nat.nth Nat.Prime (n - R (n - 1))`; also `a 1 = A 3 / A 1 = 3`.
7. (`block_value`) With `n = blockStart j + t`, `t ≤ j + 1`: `R (n - 1) = j + 1` for `t = 0` and
   `j + 2` for `t ≥ 1`, which gives `a n = oddPrime (primeStart j + (t - 1))`.

Prior work and credit: the conjecture is Thomas Scheuerle's (OEIS A357057, 2022). Steps 1 and the
A356886 infrastructure (`first`, `step`, `mem_terms`, `get_terms`, `gap_lt`, `at_gap_zero`,
`at_gap_pos`, `candidate_exists`, `positive`, `chosen`, `chosen_le`) are adapted from the merged
proof `proofs/oeis-a356886.lean` by xor2k (PR 65996). The indexing fault of the earlier statement
was found by CydeWeys (issue 201537).
Proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_oeis_a357057_c2_aux

open OMA.S_oeis_a357057_c2

/-! Infrastructure adapted from the merged proof `proofs/oeis-a356886.lean` (xor2k, PR 65996). -/

def gap (n : ℕ) := 2 ^ Nat.clog 2 n - n

theorem first : A 1 = 1 := by simp [A, terms]

theorem step (j : ℕ) : A (j + 2) = next (j + 2) (terms j) := by
  simp [A, terms, show j + 2 - 1 = j + 1 by omega]

theorem length_terms (j : ℕ) : (terms j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

theorem mem_terms (j x : ℕ) :
    x ∈ terms j ↔ ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ A i = x := by
  induction j with
  | zero =>
    simp only [terms, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, by omega, by omega, first⟩
    · rintro ⟨i, hi, hj, he⟩
      have : i = 1 := by omega
      subst i
      exact he.symm.trans first
  | succ j ih =>
    rw [terms, List.mem_cons, ih, ← step]
    constructor
    · rintro (rfl | ⟨i, hi, hj, rfl⟩)
      · exact ⟨j + 2, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hj, rfl⟩
      by_cases h : i = j + 2
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i, hi, by omega, rfl⟩

theorem get_terms (j r : ℕ) (hr : r ≤ j) :
    (terms j).reverse.getD r 0 = A (r + 1) := by
  induction j with
  | zero =>
    have : r = 0 := by omega
    subst r
    simp [terms, first]
  | succ j ih =>
    rw [terms, List.reverse_cons]
    by_cases h : r ≤ j
    · rw [List.getD_append _ _ _ _ (by simpa [length_terms] using Nat.lt_succ_of_le h)]
      exact ih h
    · have : r = j + 1 := by omega
      subst r
      rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
      simp [length_terms, step]

theorem gap_lt {n : ℕ} (hn : 1 < n) : gap n < n := by
  have h : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
  have he' : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
    conv_lhs => rw [← he, pow_succ]
  unfold gap
  omega

theorem at_gap_zero (j : ℕ) (h : gap (j + 2) = 0) :
    A (j + 2) = j + 2 := by
  rw [step, next, if_pos (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) = 0 from h)]

theorem at_gap_pos (j : ℕ) (h : gap (j + 2) ≠ 0) :
    A (j + 2) =
      sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
        v = p * A (gap (j + 2))} := by
  have hg := gap_lt (n := j + 2) (by omega)
  have he : gap (j + 2) - 1 + 1 = gap (j + 2) := by omega
  rw [step, next, if_neg (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) ≠ 0 from h)]
  change sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    v = p * (terms j).reverse.getD (gap (j + 2) - 1) 0} = _
  rw [get_terms _ _ (by omega), he]

theorem candidate_exists (j x : ℕ) (hx : 0 < x) :
    Set.Nonempty {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ v = p * x} := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes ((terms j).sum + 3)
  refine ⟨p * x, ?_, p, hp', by omega, rfl⟩
  intro hm
  have hs := List.le_sum_of_mem hm
  have hl : p ≤ p * x := by simpa using Nat.mul_le_mul_left p (show 1 ≤ x by omega)
  omega

theorem positive (n : ℕ) (hn : 1 ≤ n) : 0 < A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | ⟨j, rfl⟩ : n = 1 ∨ ∃ j, n = j + 2 := by
      by_cases h : n = 1
      · exact Or.inl h
      · exact Or.inr ⟨n - 2, by omega⟩
    · simp [first]
    by_cases h : gap (j + 2) = 0
    · rw [at_gap_zero j h]
      omega
    · have hp := ih _ (gap_lt (by omega)) (by omega : 1 ≤ gap (j + 2))
      rw [at_gap_pos j h]
      obtain ⟨_, p, pp, _, he⟩ := Nat.sInf_mem (candidate_exists j _ hp)
      rw [he]
      exact Nat.mul_pos pp.pos hp

theorem chosen (j : ℕ) (h : gap (j + 2) ≠ 0) :
    A (j + 2) ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      A (j + 2) = p * A (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_mem (candidate_exists j _ (positive _ (by omega)))

theorem chosen_le (j : ℕ) (h : gap (j + 2) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : p * A (gap (j + 2)) ∉ terms j) :
    A (j + 2) ≤ p * A (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_le ⟨hm, p, hp, hp2, rfl⟩

/-! New material for A357057. -/

/-- `x` occurs among `A 1, ..., A (i - 1)`. -/
def earlier (i x : ℕ) : Prop := ∃ i', 1 ≤ i' ∧ i' < i ∧ A i' = x

theorem mem_terms_iff (j x : ℕ) : x ∈ terms j ↔ earlier (j + 2) x := by
  rw [mem_terms]
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, h1, by omega, h3⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, h1, by omega, h3⟩

theorem gap_add {i : ℕ} (_hi : 1 ≤ i) : gap i + i = 2 ^ Nat.clog 2 i := by
  have := Nat.le_pow_clog (by decide : 1 < 2) i
  unfold gap
  omega

theorem pow_clog_even {i : ℕ} (hi : 2 ≤ i) : 2 ^ Nat.clog 2 i % 2 = 0 := by
  have hm : 1 ≤ Nat.clog 2 i := Nat.clog_pos (by decide : 1 < 2) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 i = k + 1 := ⟨Nat.clog 2 i - 1, by omega⟩
  rw [hk, pow_succ]
  simp

theorem nth_ne_two {c : ℕ} (hc : 1 ≤ c) : Nat.nth Nat.Prime c ≠ 2 := by
  have := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (show 0 < c by omega)
  rw [Nat.nth_prime_zero_eq_two] at this
  exact ne_of_gt this

theorem odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two hp2)

theorem parity (i : ℕ) (hi : 1 ≤ i) : A i % 2 = i % 2 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain rfl | ⟨j, rfl⟩ : i = 1 ∨ ∃ j, i = j + 2 := by
      by_cases h : i = 1
      · exact Or.inl h
      · exact Or.inr ⟨i - 2, by omega⟩
    · simp [first]
    have hev := pow_clog_even (i := j + 2) (by omega)
    have hsum := gap_add (i := j + 2) (by omega)
    by_cases h : gap (j + 2) = 0
    · rw [at_gap_zero j h]
    · obtain ⟨_, p, hp, hp2, he⟩ := chosen j h
      have ih' := ih (gap (j + 2)) (gap_lt (by omega)) (by omega)
      have hpo := odd_of_prime_ne_two hp hp2
      rw [he, Nat.mul_mod, hpo, ih']
      omega

theorem A_ge_two (i : ℕ) (hi : 2 ≤ i) : 2 ≤ A i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  by_cases h : gap (j + 2) = 0
  · rw [at_gap_zero j h]
    omega
  · obtain ⟨_, p, hp, _, he⟩ := chosen j h
    have := positive (gap (j + 2)) (by omega)
    rw [he]
    have := hp.two_le
    nlinarith

theorem A_eq_one {i : ℕ} (hi : 1 ≤ i) (h : A i = 1) : i = 1 := by
  by_contra hne
  have := A_ge_two i (by omega)
  omega

/-- An odd index `i ≥ 2` is not a power of two. -/
theorem gap_ne_zero_of_odd {i : ℕ} (hi : 2 ≤ i) (hodd : i % 2 = 1) : gap i ≠ 0 := by
  intro h
  have hsum := gap_add (i := i) (by omega)
  have hev := pow_clog_even hi
  omega

/-- A term with an odd index that is prime sits at an index `2^m - 1`. -/
theorem prime_index {i : ℕ} (hi : 1 ≤ i) (hodd : i % 2 = 1) (hp : (A i).Prime) :
    gap i = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := by
    refine ⟨i - 2, ?_⟩
    by_contra hne
    have : i = 1 := by omega
    subst this
    rw [first] at hp
    exact Nat.not_prime_one hp
  have hg := gap_ne_zero_of_odd (i := j + 2) (by omega) hodd
  obtain ⟨_, p, hp', _, he⟩ := chosen j hg
  rw [he] at hp
  have h1 : A (gap (j + 2)) = 1 := by
    rcases Nat.prime_mul_iff.mp hp with h' | h'
    · exact h'.2
    · exact (hp'.ne_one h'.2).elim
  exact A_eq_one (by omega) h1

/-- Pinning down the multiplier chosen at a non-power index. -/
theorem pin (i : ℕ) (hi : 2 ≤ i) (hg : gap i ≠ 0) (c0 : ℕ) (hc0 : 1 ≤ c0)
    (hnot : ¬ earlier i (Nat.nth Nat.Prime c0 * A (gap i)))
    (hlow : ∀ c, 1 ≤ c → c < c0 → earlier i (Nat.nth Nat.Prime c * A (gap i))) :
    A i = Nat.nth Nat.Prime c0 * A (gap i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  obtain ⟨hfresh, p, hp, hp2, he⟩ := chosen j hg
  have hpos := positive (gap (j + 2)) (by omega)
  have hpc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hc1 : 1 ≤ Nat.count Nat.Prime p := by
    by_contra h0
    have h0' : Nat.count Nat.Prime p = 0 := by omega
    rw [h0', Nat.nth_prime_zero_eq_two] at hpc
    exact hp2 hpc.symm
  rcases lt_trichotomy (Nat.count Nat.Prime p) c0 with h | h | h
  · exfalso
    apply hfresh
    rw [mem_terms_iff, he, ← hpc]
    exact hlow _ hc1 h
  · rw [he, ← hpc, h]
  · exfalso
    have hm : Nat.nth Nat.Prime c0 * A (gap (j + 2)) ∉ terms j := by
      rw [mem_terms_iff]
      exact hnot
    have hle := chosen_le j hg (Nat.prime_nth_prime c0) (nth_ne_two hc0) hm
    have hlt : Nat.nth Nat.Prime c0 < p := by
      rw [← hpc]
      exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr h
    have := Nat.mul_lt_mul_of_pos_right hlt hpos
    omega

theorem two_pow_pred {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- Bounds for the index `2^n - 2^j + 1` with `1 ≤ j < n`. -/
theorem s_bounds {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    2 ^ (n - 1) < 2 ^ n - 2 ^ j + 1 ∧ 2 ^ n - 2 ^ j + 1 ≤ 2 ^ n ∧ 2 ^ j ≤ 2 ^ (n - 1) ∧
      2 ≤ 2 ^ j := by
  have h1 := two_pow_pred (n := n) (by omega)
  have h2 : 2 ^ j ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  simp only [pow_one] at h3
  refine ⟨by omega, by omega, h2, h3⟩

theorem clog_s {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : Nat.clog 2 (2 ^ n - 2 ^ j + 1) = n := by
  obtain ⟨b1, b2, -, -⟩ := s_bounds hj hjn
  have hu := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr b2
  have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr b1
  omega

theorem gap_s {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : gap (2 ^ n - 2 ^ j + 1) = 2 ^ j - 1 := by
  obtain ⟨-, b2, -, b4⟩ := s_bounds hj hjn
  have b5 : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := gap_add (i := 2 ^ n - 2 ^ j + 1) (by omega)
  rw [clog_s hj hjn] at h
  omega

theorem clog_m1 {j : ℕ} (hj : 2 ≤ j) : Nat.clog 2 (2 ^ j - 1) = j := by
  have h1 := two_pow_pred (n := j) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [pow_one] at h2
  have hu := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show 2 ^ j - 1 ≤ 2 ^ j by omega)
  have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2 ^ (j - 1) < 2 ^ j - 1 by omega)
  omega

theorem gap_m1 {j : ℕ} (hj : 2 ≤ j) : gap (2 ^ j - 1) = 1 := by
  have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [pow_one] at h2
  unfold gap
  rw [clog_m1 hj]
  omega

/-- An index with `gap i = 1` is `2 ^ clog i - 1`, and `clog i ≥ 2` if `i ≥ 3`. -/
theorem gap_one {i : ℕ} (hi : 3 ≤ i) (hg : gap i = 1) :
    2 ≤ Nat.clog 2 i ∧ i = 2 ^ Nat.clog 2 i - 1 := by
  have hs := gap_add (i := i) (by omega)
  refine ⟨?_, by omega⟩
  by_contra h
  have : 2 ^ Nat.clog 2 i ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [pow_one] at this
  omega

/-- A356886 at `2^j - 1` is the `j`-th prime (`Nat.nth Nat.Prime (j - 1)`), for `j ≥ 2`. -/
theorem A_mersenne : ∀ j, 2 ≤ j → A (2 ^ j - 1) = Nat.nth Nat.Prime (j - 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
  intro hj
  have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  simp only [show (2 : ℕ) ^ 2 = 4 by norm_num] at h4
  have hg := gap_m1 hj
  have key := pin (2 ^ j - 1) (by omega) (by omega) (j - 1) (by omega) ?_ ?_
  · rw [key, hg, first, mul_one]
  · rintro ⟨i', h1, h2, h3⟩
    rw [hg, first, mul_one] at h3
    have hpr : (A i').Prime := h3 ▸ Nat.prime_nth_prime _
    have hodd : i' % 2 = 1 := by
      rw [← parity i' h1, h3]
      exact odd_of_prime_ne_two (Nat.prime_nth_prime _) (nth_ne_two (by omega))
    have hg' := prime_index h1 hodd hpr
    have hi3 : 3 ≤ i' := by
      by_contra hlt
      have : i' = 1 := by omega
      subst this
      rw [first] at hpr
      exact Nat.not_prime_one hpr
    obtain ⟨hm2, hie⟩ := gap_one hi3 hg'
    have hmj : Nat.clog 2 i' < j := by
      have : 2 ^ Nat.clog 2 i' < 2 ^ j := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have := ih _ hmj hm2
    rw [← hie, h3] at this
    have := Nat.nth_injective Nat.infinite_setOfPred_prime this
    omega
  · intro c hc1 hc
    have hlt : 2 ^ (c + 1) < 2 ^ j := (Nat.pow_lt_pow_iff_right (by norm_num)).mpr (by omega)
    have h2 : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨2 ^ (c + 1) - 1, by omega, by omega, ?_⟩
    rw [ih (c + 1) (by omega) (by omega), hg, first, mul_one]
    rfl

/-- Two products of odd primes agree only up to order. -/
theorem prime_pair {u v u' v' : ℕ}
    (h : Nat.nth Nat.Prime u * Nat.nth Nat.Prime v = Nat.nth Nat.Prime u' * Nat.nth Nat.Prime v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hu := Nat.prime_nth_prime u
  have hd : Nat.nth Nat.Prime u ∣ Nat.nth Nat.Prime u' * Nat.nth Nat.Prime v' :=
    ⟨Nat.nth Nat.Prime v, h.symm⟩
  rcases (Nat.Prime.dvd_mul hu).mp hd with hd | hd
  · have e := (Nat.prime_dvd_prime_iff_eq hu (Nat.prime_nth_prime u')).mp hd
    rw [e] at h
    have e2 := Nat.eq_of_mul_eq_mul_left (Nat.prime_nth_prime u').pos h
    exact Or.inl ⟨hinj e, hinj e2⟩
  · have e := (Nat.prime_dvd_prime_iff_eq hu (Nat.prime_nth_prime v')).mp hd
    rw [e, mul_comm (Nat.nth Nat.Prime u')] at h
    have e2 := Nat.eq_of_mul_eq_mul_left (Nat.prime_nth_prime v').pos h
    exact Or.inr ⟨hinj e, hinj e2⟩

/-- A term that is a product of two odd primes sits at an index `2^n - 2^j + 1`, `2 ≤ j < n`. -/
theorem semi_index {i u v : ℕ} (hi : 1 ≤ i) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : A i = Nat.nth Nat.Prime u * Nat.nth Nat.Prime v) :
    ∃ n j, 2 ≤ j ∧ j < n ∧ i = 2 ^ n - 2 ^ j + 1 := by
  have hP := Nat.prime_nth_prime u
  have hQ := Nat.prime_nth_prime v
  have hPo := odd_of_prime_ne_two hP (nth_ne_two hu)
  have hQo := odd_of_prime_ne_two hQ (nth_ne_two hv)
  have hodd : i % 2 = 1 := by
    rw [← parity i hi, he, Nat.mul_mod, hPo, hQo]
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have : i = 1 := by omega
    subst this
    rw [first] at he
    have := hP.two_le
    have := hQ.two_le
    nlinarith
  obtain ⟨j0, rfl⟩ : ∃ j0, i = j0 + 2 := ⟨i - 2, by omega⟩
  have hg := gap_ne_zero_of_odd (i := j0 + 2) (by omega) hodd
  obtain ⟨_, p, hp, _, hpe⟩ := chosen j0 hg
  generalize hgdef : gap (j0 + 2) = g at hpe hg
  have hgprime : (A g).Prime := by
    have hd : p ∣ Nat.nth Nat.Prime u * Nat.nth Nat.Prime v := ⟨A g, by rw [← he, hpe]⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
    · have e := (Nat.prime_dvd_prime_iff_eq hp hP).mp hd
      rw [he, e] at hpe
      have := Nat.eq_of_mul_eq_mul_left hP.pos hpe
      rw [← this]
      exact hQ
    · have e := (Nat.prime_dvd_prime_iff_eq hp hQ).mp hd
      rw [he, e, mul_comm] at hpe
      have := Nat.eq_of_mul_eq_mul_left hQ.pos hpe
      rw [← this]
      exact hP
  have hsum := gap_add (i := j0 + 2) (by omega)
  rw [hgdef] at hsum
  have hev := pow_clog_even (i := j0 + 2) (by omega)
  have hgodd : g % 2 = 1 := by omega
  have hg1 := prime_index (i := g) (by omega) hgodd hgprime
  have hg3 : 3 ≤ g := by
    by_contra hlt
    have : g = 1 := by omega
    rw [this, first] at hgprime
    exact Nat.not_prime_one hgprime
  obtain ⟨hj2, hge⟩ := gap_one hg3 hg1
  have hpred : 2 ^ (Nat.clog 2 (j0 + 2) - 1) < j0 + 2 :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < j0 + 2 by omega)
  have hclog := Nat.clog_pos (by decide : 1 < 2) (show 1 < j0 + 2 by omega)
  have htp := two_pow_pred (n := Nat.clog 2 (j0 + 2)) hclog
  have hjn : Nat.clog 2 g ≤ Nat.clog 2 (j0 + 2) - 1 := by
    have : 2 ^ Nat.clog 2 g ≤ 2 ^ (Nat.clog 2 (j0 + 2) - 1) := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  exact ⟨Nat.clog 2 (j0 + 2), Nat.clog 2 g, hj2, by omega, by omega⟩

theorem s_lt {n j n' j' : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hj' : 1 ≤ j') (hjn' : j' < n')
    (h : 2 ^ n' - 2 ^ j' + 1 < 2 ^ n - 2 ^ j + 1) : n' < n ∨ n' = n ∧ j < j' := by
  obtain ⟨a1, a2, a3, a4⟩ := s_bounds hj hjn
  obtain ⟨b1, b2, b3, b4⟩ := s_bounds hj' hjn'
  have : n' - 1 < n :=
    (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).mp (show 2 ^ (n' - 1) < 2 ^ n by omega)
  by_cases he : n' = n
  · subst he
    refine Or.inr ⟨rfl, (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).mp
      (show 2 ^ j < 2 ^ j' by omega)⟩
  · exact Or.inl (by omega)

theorem lt_s {n j n' j' : ℕ} (hj : 1 ≤ j) (hjn : j < n) (hj' : 1 ≤ j') (hjn' : j' < n')
    (h : n' < n ∨ n' = n ∧ j < j') : 2 ^ n' - 2 ^ j' + 1 < 2 ^ n - 2 ^ j + 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := s_bounds hj hjn
  obtain ⟨b1, b2, b3, b4⟩ := s_bounds hj' hjn'
  rcases h with h | ⟨rfl, h⟩
  · have : 2 ^ n' ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ j < 2 ^ j' := (Nat.pow_lt_pow_iff_right (by norm_num)).mpr h
    omega

theorem R_ex (m : ℕ) : ∃ k, 2 * m ≤ k * (k + 1) := ⟨2 * m, by nlinarith⟩

/-- `R m` is the least `k` with `m ≤ k(k+1)/2`. -/
def R (m : ℕ) : ℕ := Nat.find (R_ex m)

theorem R_spec (m : ℕ) : 2 * m ≤ R m * (R m + 1) := Nat.find_spec (R_ex m)

theorem R_le_iff {m k : ℕ} : R m ≤ k ↔ 2 * m ≤ k * (k + 1) := by
  constructor
  · intro h
    have := R_spec m
    nlinarith [Nat.mul_le_mul h (Nat.add_le_add_right h 1)]
  · intro h
    exact Nat.find_min' _ h

theorem lt_R_iff {m k : ℕ} : k < R m ↔ k * (k + 1) < 2 * m := by
  rw [← not_le, R_le_iff, not_le]

theorem R_le_self (m : ℕ) : R m ≤ m := by
  apply R_le_iff.mpr
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · nlinarith

theorem R_pos {m : ℕ} (h : 1 ≤ m) : 1 ≤ R m := lt_R_iff.mpr (by omega)

theorem R_mono {m m' : ℕ} (h : m ≤ m') : R m ≤ R m' :=
  R_le_iff.mpr (le_trans (by omega) (R_spec m'))

theorem R_step (m : ℕ) : R (m + R m) ≤ R m + 1 := by
  apply R_le_iff.mpr
  have := R_spec m
  nlinarith

/-- The key arithmetic fact. -/
theorem L0 (a b : ℕ) (hb : 1 ≤ b) : a + R a < b ↔ a + R b ≤ b := by
  constructor
  · intro h
    obtain ⟨e, rfl⟩ : ∃ e, b = a + (R a + 1 + e) := ⟨b - a - R a - 1, by omega⟩
    have hk := R_spec a
    have : R (a + (R a + 1 + e)) ≤ R a + 1 + e := by
      apply R_le_iff.mpr
      nlinarith
    omega
  · intro h
    have hs := R_pos hb
    have hsb := R_spec b
    obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    have hs' : R (a + (c + 1)) ≤ c + 1 := by omega
    have : R a ≤ c := by
      apply R_le_iff.mpr
      nlinarith [Nat.mul_le_mul hs' (Nat.add_le_add_right hs' 1)]
    omega

/-- One-based form: for `x ≥ 1`, `y ≥ 2`. -/
theorem L1 (x y : ℕ) (hx : 1 ≤ x) (hy : 2 ≤ y) :
    x + R (x - 1) < y ↔ x + R (y - 1) ≤ y := by
  have := L0 (x - 1) (y - 1) (by omega)
  constructor
  · intro h
    have := this.mp (by omega)
    omega
  · intro h
    have := this.mpr (by omega)
    omega

/-- The prime index picked by base `j` in row `n`. -/
def pi (n j : ℕ) : ℕ := if n ≤ j + R (j - 1) then n - R (j - 1) else n

theorem pi_ge_two {n j : ℕ} (hj : 2 ≤ j) (hn : j < n) : 2 ≤ pi n j := by
  have h1 := R_le_self (j - 1)
  unfold pi
  split_ifs <;> omega

theorem pi_strict {n n' j : ℕ} (hj : 2 ≤ j) (hn' : j < n') (hnn : n' < n) :
    pi n' j < pi n j := by
  have h1 := R_le_self (j - 1)
  unfold pi
  split_ifs <;> omega

theorem pi_notb {n j n' j' : ℕ} (hj : 2 ≤ j) (hn : j < n) (hj' : 2 ≤ j') (hn' : j' < n')
    (hord : n' < n ∨ n' = n ∧ j < j') (h1 : j' = pi n j) (h2 : pi n' j' = j) : False := by
  have hr1 := R_le_self (j - 1)
  have hr0 := R_pos (m := j - 1) (by omega)
  by_cases hlow : n ≤ j + R (j - 1)
  · rw [pi, if_pos hlow] at h1
    have hjj : j' ≤ j := by omega
    have hm := R_mono (m := j' - 1) (m' := j - 1) (by omega)
    rw [pi] at h2
    split_ifs at h2 with hl'
    · have he : j' = j := by omega
      subst he
      omega
    · have := (L1 j' j (by omega) hj).mp (by omega)
      omega
  · rw [pi, if_neg hlow] at h1
    omega

theorem pi_low {n j l : ℕ} (hj : 2 ≤ j) (hn : j < n) (hl : 2 ≤ l) (hlt : l < pi n j) :
    ∃ n'' j'', 2 ≤ j'' ∧ j'' < n'' ∧ (n'' < n ∨ n'' = n ∧ j < j'') ∧
      ((j'' = j ∧ pi n'' j'' = l) ∨ (j'' = l ∧ pi n'' j'' = j)) := by
  have hr1 := R_le_self (j - 1)
  have hr0 := R_pos (m := j - 1) (by omega)
  have hpi : pi n j ≤ n := by unfold pi; split_ifs <;> omega
  by_cases hA : l + R (j - 1) ≤ j
  · -- base `l` picks `j` in row `j` (its high phase)
    have hL := (L1 l j (by omega) hj).mpr hA
    refine ⟨j, l, hl, by omega, Or.inl hn, Or.inr ⟨rfl, ?_⟩⟩
    rw [pi, if_neg (by omega)]
  by_cases hB : l ≤ j
  · -- base `j` picks `l` in row `l + r` (its low phase)
    refine ⟨l + R (j - 1), j, hj, by omega, Or.inl ?_, Or.inl ⟨rfl, ?_⟩⟩
    · unfold pi at hlt
      split_ifs at hlt <;> omega
    · rw [pi, if_pos (by omega)]
      omega
  -- now `j < l`, so we are in the high phase of `j`
  have hhigh : ¬ n ≤ j + R (j - 1) := by
    intro h
    rw [pi, if_pos h] at hlt
    omega
  rw [pi, if_neg hhigh] at hlt
  by_cases hC : l ≤ j + R (j - 1)
  · -- base `l` picks `j` in row `j + R (l - 1)` (its low phase)
    have hL : ¬ (j + R (l - 1) ≤ l) := by
      intro h
      have := (L1 j l (by omega) (by omega)).mpr h
      omega
    have hst := R_step (j - 1)
    have hmo := R_mono (m := l - 1) (m' := j - 1 + R (j - 1)) (by omega)
    refine ⟨j + R (l - 1), l, hl, by omega, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · by_cases he : j + R (l - 1) = n
      · exact Or.inr ⟨he, by omega⟩
      · exact Or.inl (by omega)
    · rw [pi, if_pos (by omega)]
      omega
  · -- base `j` picks `l` in row `l` (its high phase)
    refine ⟨l, j, hj, by omega, Or.inl hlt, Or.inl ⟨rfl, ?_⟩⟩
    rw [pi, if_neg hC]

/-- The main lemma: for `2 ≤ j < n`, `A356886(2^n - 2^j + 1) = P_{pi n j} * P_j`, where `P_l` is the
`l`-th prime `Nat.nth Nat.Prime (l - 1)`. -/
theorem semi_value : ∀ i n j, 2 ≤ j → j < n → i = 2 ^ n - 2 ^ j + 1 →
    A i = Nat.nth Nat.Prime (pi n j - 1) * Nat.nth Nat.Prime (j - 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
  intro n j hj hjn hi
  obtain ⟨b1, b2, b3, b4⟩ := s_bounds (show 1 ≤ j by omega) hjn
  have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  simp only [show (2 : ℕ) ^ 2 = 4 by norm_num] at h4
  have hgap : gap i = 2 ^ j - 1 := by rw [hi]; exact gap_s (by omega) hjn
  have hAg : A (gap i) = Nat.nth Nat.Prime (j - 1) := by rw [hgap]; exact A_mersenne j hj
  have hpi2 := pi_ge_two hj hjn
  have key := pin i (by omega) (by omega) (pi n j - 1) (by omega) ?_ ?_
  · rw [key, hAg]
  · rintro ⟨i', h1, h2, h3⟩
    rw [hAg] at h3
    obtain ⟨n', j', hj', hjn', hi'⟩ := semi_index h1 (u := pi n j - 1) (v := j - 1)
      (by omega) (by omega) h3
    have hord := s_lt (show 1 ≤ j by omega) hjn (show 1 ≤ j' by omega) hjn' (by omega)
    have hv := ih i' h2 n' j' hj' hjn' hi'
    rw [hv] at h3
    have hpi2' := pi_ge_two hj' hjn'
    rcases prime_pair h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have he : j' = j := by omega
      subst he
      rcases hord with h | ⟨_, h⟩
      · have := pi_strict hj hjn' h
        omega
      · omega
    · exact pi_notb hj hjn hj' hjn' hord (by omega) (by omega)
  · intro c hc1 hc
    obtain ⟨n'', j'', hj'', hjn'', hord, hcase⟩ := pi_low hj hjn (l := c + 1) (by omega) (by omega)
    have hlt := lt_s (show 1 ≤ j by omega) hjn (show 1 ≤ j'' by omega) hjn'' hord
    obtain ⟨c1, c2, c3, c4⟩ := s_bounds (show 1 ≤ j'' by omega) hjn''
    refine ⟨2 ^ n'' - 2 ^ j'' + 1, by omega, by omega, ?_⟩
    rw [ih _ (by omega) n'' j'' hj'' hjn'' rfl, hAg]
    rcases hcase with ⟨rfl, e⟩ | ⟨e1, e2⟩
    · rw [e]
      rfl
    · rw [e2, e1, mul_comm]
      rfl

theorem R_zero : R 0 = 0 := Nat.le_zero.mp (R_le_iff.mpr (by norm_num))

/-- The closed form: `a n = P_{n + 1 - R (n - 1)}`, i.e. `Nat.nth Nat.Prime (n - R (n - 1))`. -/
theorem a_formula (n : ℕ) (hn : 1 ≤ n) : a n = Nat.nth Nat.Prime (n - R (n - 1)) := by
  unfold a
  by_cases h1 : n = 1
  · subst h1
    have h3 : A (2 ^ 2 - 1) = Nat.nth Nat.Prime (2 - 1) := A_mersenne 2 le_rfl
    norm_num at h3
    rw [R_zero]
    norm_num
    rw [h3, first]
  · have hn2 : 2 ≤ n := by omega
    have hr := R_pos (m := n - 1) (by omega)
    have hpow : 2 ^ n + 1 = 2 ^ (n + 1) - 2 ^ n + 1 := by
      rw [pow_succ]
      omega
    have hv := semi_value (2 ^ n + 1) (n + 1) n hn2 (by omega) hpow
    have hpi : pi (n + 1) n = n + 1 - R (n - 1) := by
      rw [pi, if_pos (by omega)]
    rw [hv, A_mersenne n hn2, hpi, show n + 1 - R (n - 1) - 1 = n - R (n - 1) by omega]
    exact Nat.mul_div_cancel _ (Nat.prime_nth_prime _).pos

theorem sum_two_add (j : ℕ) : ∑ i ∈ Finset.range j, (2 + i) = ∑ i ∈ Finset.range j, (1 + i) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem sum_one_add (j : ℕ) : 2 * ∑ i ∈ Finset.range j, (1 + i) = j * (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem R_block0 (j : ℕ) : R (1 + blockStart j - 2) = j + 1 := by
  have hs := sum_two_add j
  have hp := sum_one_add j
  unfold blockStart
  apply le_antisymm
  · apply R_le_iff.mpr
    rw [show 1 + (2 + ∑ i ∈ Finset.range j, (2 + i)) - 2 = 1 + ∑ i ∈ Finset.range j, (2 + i) by omega]
    nlinarith
  · apply Nat.succ_le_of_lt
    apply lt_R_iff.mpr
    rw [show 1 + (2 + ∑ i ∈ Finset.range j, (2 + i)) - 2 = 1 + ∑ i ∈ Finset.range j, (2 + i) by omega]
    nlinarith

theorem R_block1 (j t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ j + 1) :
    R (blockStart j + t - 1) = j + 2 := by
  have hs := sum_two_add j
  have hp := sum_one_add j
  unfold blockStart
  apply le_antisymm
  · apply R_le_iff.mpr
    rw [show 2 + ∑ i ∈ Finset.range j, (2 + i) + t - 1 = 1 + ∑ i ∈ Finset.range j, (2 + i) + t by
      omega]
    nlinarith
  · apply Nat.succ_le_of_lt
    apply lt_R_iff.mpr
    rw [show 2 + ∑ i ∈ Finset.range j, (2 + i) + t - 1 = 1 + ∑ i ∈ Finset.range j, (2 + i) + t by
      omega]
    nlinarith

theorem block_value (j t : ℕ) (ht : t ≤ j + 1) :
    a (blockStart j + t) = oddPrime (primeStart j + (t - 1)) := by
  have hs := sum_two_add j
  have hb : 2 ≤ blockStart j := by unfold blockStart; omega
  rw [a_formula _ (by omega), oddPrime]
  congr 1
  by_cases ht0 : t = 0
  · subst ht0
    have := R_block0 j
    rw [show 1 + blockStart j - 2 = blockStart j + 0 - 1 by omega] at this
    rw [this]
    unfold blockStart primeStart
    omega
  · have := R_block1 j t (by omega) ht
    rw [this]
    unfold blockStart primeStart
    omega

end OMA_oeis_a357057_c2_aux


open OMA_oeis_a357057_c2_aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a357057_c2.main := by
  open OMA.S_oeis_a357057_c2 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : x + 1 < y + 1)
  · ext q
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨Nat.prime_nth_prime _, ?_⟩
      have := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (show 0 < k + 1 by omega)
      rw [Nat.nth_prime_zero_eq_two] at this
      exact this
    · rintro ⟨hq, hq2⟩
      have hc := Nat.nth_count hq
      have hc1 : 1 ≤ Nat.count Nat.Prime q := by
        by_contra h0
        rw [show Nat.count Nat.Prime q = 0 by omega, Nat.nth_prime_zero_eq_two] at hc
        omega
      refine ⟨Nat.count Nat.Prime q - 1, ?_⟩
      rw [oddPrime, show Nat.count Nat.Prime q - 1 + 1 = Nat.count Nat.Prime q by omega, hc]
  · rw [a_formula 1 le_rfl, R_zero]
    exact Nat.nth_prime_one_eq_three
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · simpa using block_value j 0 (by omega)
    · simpa using block_value j 1 (by omega)
    · intro t ht
      have := block_value j (2 + t) (by omega)
      rw [show blockStart j + (2 + t) = blockStart j + 2 + t by omega,
        show 2 + t - 1 = 1 + t by omega, ← add_assoc] at this
      exact this
