import OMAStatements.S_oeis_a297469_c2
import Mathlib

-- Problem: OEIS A297469, conjecture of Sloane for the sequence bb of Kimberling's system
-- aa(n) = least new, bb(n) = aa(n) + cc(n-1), cc(n) = least new (aa(0), bb(0), cc(0) = 1, 2, 3):
-- bb(2t) = 10t + 1 + [the exponent of 2 in t is odd] for t >= 1, and bb(2t+1) = 10t + 7.
-- Parent: statements/oeis-a297469.lean and proofs/oeis-a297469.lean (merged upstream).
-- This file: proof of statements/oeis-a297469-c2.lean. Lemmas mex_eq to main' are the
-- parent proof by @schulzee, copied with credit; inv additionally records aa.
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Let e(j) = 1 if j = 0 or the exponent of 2 in j is even, else 0, and
-- BB(j) = 5j + 1 + e(j). Then e(2t+1) = 1 and e(2t) + e(t) = 1 for t >= 1. Invariant: after
-- step n the set of placed numbers is {1, ..., cc(n)} together with the numbers BB(j), j <= n;
-- bb(n) = BB(n); cc(2t) = 5t + 3 and cc(2t+1) = 5t + 5. The numbers BB(j) are 1 or 2 modulo 5.
-- Step 2t+1: the least new number is 5t + 4, so bb = 10t + 7 = BB(2t+1), and then the least
-- new number is 5t + 5. Step 2t+2: exactly one of 5t + 6, 5t + 7 is BB(t+1), which is already
-- placed; the other one is aa, namely 5(t+1) + 2 - e(t+1). So
-- bb = 10(t+1) + 2 - e(t+1) = BB(2t+2), and then the least new number is 5t + 8.

namespace OMA.A297469c2

open OMA.S_oeis_a297469_c2

lemma mex_eq (s : Finset ℕ) (m : ℕ) (hm : 0 < m) (hns : m ∉ s)
    (hall : ∀ k, 0 < k → k < m → k ∈ s) : leastNew s = m := by
  unfold leastNew
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, hns⟩
  · refine le_csInf ⟨m, hm, hns⟩ ?_
    rintro k ⟨hk, hks⟩
    by_contra hlt
    grind

/-- The correction term: bb(j) = 5 j + 1 + e(j). -/
def e (j : ℕ) : ℕ := if j = 0 ∨ Even (padicValNat 2 j) then 1 else 0

lemma e_le (j : ℕ) : e j ≤ 1 := by
  unfold e; split_ifs <;> omega

lemma e_odd (t : ℕ) : e (2 * t + 1) = 1 := by
  unfold e
  rw [if_pos]
  right
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  exact ⟨0, rfl⟩

lemma e_even (t : ℕ) (ht : 1 ≤ t) : e (2 * t) + e t = 1 := by
  have hv : padicValNat 2 (2 * t) = padicValNat 2 t + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self, add_comm]
  unfold e
  rw [hv]
  by_cases h : Even (padicValNat 2 t)
  · grind
  · grind

/-- The closed form of bb. -/
def BB (n : ℕ) : ℕ := 5 * n + 1 + e n

lemma step_even (t : ℕ) (U : Finset ℕ)
    (hU : ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 3) ∨ ∃ j, j ≤ 2 * t ∧ k = BB j) :
    leastNew U = 5 * t + 4 ∧
    leastNew (insert (5 * t + 4 + (5 * t + 3)) (insert (5 * t + 4) U)) = 5 * t + 5 ∧
    ∀ k, k ∈ insert (5 * t + 5) (insert (5 * t + 4 + (5 * t + 3)) (insert (5 * t + 4) U)) ↔
      (1 ≤ k ∧ k ≤ 5 * t + 5) ∨ ∃ j, j ≤ 2 * t + 1 ∧ k = BB j := by
  have hBB : BB (2 * t + 1) = 5 * t + 4 + (5 * t + 3) := by
    unfold BB; rw [e_odd]; ring
  have notBB : ∀ k, (k = 5 * t + 4 ∨ k = 5 * t + 5) → ¬ ∃ j, j ≤ 2 * t ∧ k = BB j := by
    rintro k hk ⟨j, -, hj⟩
    have := e_le j
    unfold BB at hj
    omega
  refine ⟨?_, ?_, ?_⟩
  · apply mex_eq _ _ (by omega)
    · grind
    · intro k hk hlt
      rw [hU]; left; omega
  · apply mex_eq _ _ (by omega)
    · grind
    · grind
  · grind

lemma step_odd (t : ℕ) (U : Finset ℕ)
    (hU : ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 5) ∨ ∃ j, j ≤ 2 * t + 1 ∧ k = BB j) :
    leastNew U = 5 * (t + 1) + 2 - e (t + 1) ∧
    leastNew (insert (5 * (t + 1) + 2 - e (t + 1) + (5 * t + 5))
      (insert (5 * (t + 1) + 2 - e (t + 1)) U)) = 5 * (t + 1) + 3 ∧
    ∀ k, k ∈ insert (5 * (t + 1) + 3) (insert (5 * (t + 1) + 2 - e (t + 1) + (5 * t + 5))
      (insert (5 * (t + 1) + 2 - e (t + 1)) U)) ↔
      (1 ≤ k ∧ k ≤ 5 * (t + 1) + 3) ∨ ∃ j, j ≤ 2 * (t + 1) ∧ k = BB j := by
  have he := e_le (t + 1)
  have hee := e_even (t + 1) (by omega)
  have hBB : BB (2 * (t + 1)) = 5 * (t + 1) + 2 - e (t + 1) + (5 * t + 5) := by
    unfold BB; omega
  have hBt : BB (t + 1) = 5 * (t + 1) + 1 + e (t + 1) := rfl
  have hBtmem : BB (t + 1) ∈ U := by grind
  -- a number BB j that is equal to 5 t + 6 or 5 t + 7 is BB (t + 1)
  have onlyBB : ∀ j, (BB j = 5 * t + 6 ∨ BB j = 5 * t + 7) → j = t + 1 := by
    intro j hj
    have := e_le j
    unfold BB at hj
    omega
  have notBB8 : ¬ ∃ j, j ≤ 2 * t + 1 ∧ 5 * (t + 1) + 3 = BB j := by
    rintro ⟨j, -, hj⟩
    have := e_le j
    unfold BB at hj
    omega
  set A := 5 * (t + 1) + 2 - e (t + 1) with hA
  have hAne : A ≠ BB (t + 1) := by rw [hBt, hA]; omega
  have hA67 : A = 5 * t + 6 ∨ A = 5 * t + 7 := by rw [hA]; omega
  have hB67 : BB (t + 1) = 5 * t + 6 ∨ BB (t + 1) = 5 * t + 7 := by rw [hBt]; omega
  have hAU : A ∉ U := by grind
  -- each number 5 t + 6, 5 t + 7 is A or BB (t + 1)
  have cover : ∀ k, (k = 5 * t + 6 ∨ k = 5 * t + 7) → k = A ∨ k = BB (t + 1) := by
    intro k hk; omega
  refine ⟨?_, ?_, ?_⟩
  · apply mex_eq _ _ (by omega) hAU
    intro k hk hlt
    rcases Nat.lt_or_ge k (5 * t + 6) with h | h
    · rw [hU]; left; omega
    · grind
  · apply mex_eq _ _ (by omega)
    · grind
    · grind
  · intro k
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, hU]
    constructor
    · grind
    · grind

lemma state_succ (n : ℕ) (a b c : ℕ) (U : Finset ℕ) (h : state n = (a, b, c, U)) :
    state (n + 1) = (leastNew U, leastNew U + c,
      leastNew (insert (leastNew U + c) (insert (leastNew U) U)),
      insert (leastNew (insert (leastNew U + c) (insert (leastNew U) U)))
        (insert (leastNew U + c) (insert (leastNew U) U))) := by
  rw [state, h]

/-- The invariant, for even and odd indices together. -/
lemma inv (t : ℕ) :
    (∃ a U, state (2 * t) = (a, BB (2 * t), 5 * t + 3, U) ∧
      ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 3) ∨ ∃ j, j ≤ 2 * t ∧ k = BB j) ∧
    (∃ a U, state (2 * t + 1) = (a, BB (2 * t + 1), 5 * t + 5, U) ∧
      ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 5) ∨ ∃ j, j ≤ 2 * t + 1 ∧ k = BB j) := by
  have odd_of_even : ∀ t, (∃ a U, state (2 * t) = (a, BB (2 * t), 5 * t + 3, U) ∧
      ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 3) ∨ ∃ j, j ≤ 2 * t ∧ k = BB j) →
      (∃ a U, state (2 * t + 1) = (a, BB (2 * t + 1), 5 * t + 5, U) ∧
      ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * t + 5) ∨ ∃ j, j ≤ 2 * t + 1 ∧ k = BB j) := by
    rintro t ⟨a, U, hst, hU⟩
    obtain ⟨s1, s2, s3⟩ := step_even t U hU
    have h := state_succ (2 * t) _ _ _ _ hst
    rw [s1, s2] at h
    refine ⟨5 * t + 4, _, ?_, s3⟩
    rw [h]
    have : BB (2 * t + 1) = 5 * t + 4 + (5 * t + 3) := by unfold BB; rw [e_odd]; ring
    rw [this]
  induction t with
  | zero =>
    have h0 : (∃ a U, state (2 * 0) = (a, BB (2 * 0), 5 * 0 + 3, U) ∧
        ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * 0 + 3) ∨ ∃ j, j ≤ 2 * 0 ∧ k = BB j) := by
      refine ⟨1, {1, 2, 3}, ?_, ?_⟩
      · rfl
      · intro k
        have : BB 0 = 2 := by unfold BB e; simp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; left; omega
        · grind
    exact ⟨h0, odd_of_even 0 h0⟩
  | succ t ih =>
    obtain ⟨a, U, hst, hU⟩ := ih.2
    obtain ⟨s1, s2, s3⟩ := step_odd t U hU
    have h := state_succ (2 * t + 1) _ _ _ _ hst
    rw [s1, s2] at h
    have hev : (∃ a U, state (2 * (t + 1)) = (a, BB (2 * (t + 1)), 5 * (t + 1) + 3, U) ∧
        ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ 5 * (t + 1) + 3) ∨ ∃ j, j ≤ 2 * (t + 1) ∧ k = BB j) := by
      refine ⟨5 * (t + 1) + 2 - e (t + 1), _, ?_, s3⟩
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, h]
      have he := e_le (t + 1)
      have hee := e_even (t + 1) (by omega)
      have : BB (2 * t + 1 + 1) = 5 * (t + 1) + 2 - e (t + 1) + (5 * t + 5) := by
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
        unfold BB; omega
      rw [this]
    exact ⟨hev, odd_of_even (t + 1) hev⟩

theorem main' :
    (∀ t : ℕ, 1 ≤ t → bb (2 * t) = 10 * t + 1 + if Odd (padicValNat 2 t) then 1 else 0) ∧
    (∀ t : ℕ, bb (2 * t + 1) = 10 * t + 7) := by
  constructor
  · intro t ht
    obtain ⟨a, U, hst, -⟩ := (inv t).1
    unfold bb
    rw [hst]
    show BB (2 * t) = _
    have hee := e_even t ht
    have het : e t = if Odd (padicValNat 2 t) then 0 else 1 := by
      unfold e
      by_cases h : Even (padicValNat 2 t)
      · grind
      · grind
    unfold BB
    by_cases h : Odd (padicValNat 2 t)
    · rw [if_pos h] at het ⊢; omega
    · rw [if_neg h] at het ⊢; omega
  · intro t
    obtain ⟨a, U, hst, -⟩ := (inv t).2
    unfold bb
    rw [hst]
    show BB (2 * t + 1) = _
    unfold BB
    rw [e_odd]; ring

/-! ## The added conjuncts (closed forms of aa, bb, cc from the parent's invariant) -/

lemma e_zero : e 0 = 1 := by unfold e; simp

lemma bb_eq (n : ℕ) : bb n = BB n := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · obtain ⟨a, U, hst, -⟩ := (inv t).1
    subst ht; unfold bb; rw [hst]
  · obtain ⟨a, U, hst, -⟩ := (inv t).2
    subst ht; unfold bb; rw [hst]

lemma cc_even (t : ℕ) : cc (2 * t) = 5 * t + 3 := by
  obtain ⟨a, U, hst, -⟩ := (inv t).1
  unfold cc; rw [hst]

lemma cc_odd (t : ℕ) : cc (2 * t + 1) = 5 * t + 5 := by
  obtain ⟨a, U, hst, -⟩ := (inv t).2
  unfold cc; rw [hst]

lemma aa_zero : aa 0 = 1 := rfl

lemma aa_odd (t : ℕ) : aa (2 * t + 1) = 5 * t + 4 := by
  obtain ⟨a, U, hst, hU⟩ := (inv t).1
  have h := state_succ (2 * t) _ _ _ _ hst
  unfold aa; rw [h]
  exact (step_even t U hU).1

lemma aa_even_succ (t : ℕ) : aa (2 * (t + 1)) + e (t + 1) = 5 * (t + 1) + 2 := by
  obtain ⟨a, U, hst, hU⟩ := (inv t).2
  have h := state_succ (2 * t + 1) _ _ _ _ hst
  have he := e_le (t + 1)
  have : aa (2 * (t + 1)) = 5 * (t + 1) + 2 - e (t + 1) := by
    unfold aa; rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, h]
    exact (step_odd t U hU).1
  omega

/-- The three closed forms, by the parity of the index. -/
lemma forms (n : ℕ) :
    (∃ t, n = 2 * t + 1 ∧ aa n = 5 * t + 4 ∧ cc n = 5 * t + 5) ∨
    (n = 0 ∧ aa n = 1 ∧ cc n = 3) ∨
    (∃ t, n = 2 * (t + 1) ∧ aa n + e (t + 1) = 5 * (t + 1) + 2 ∧ cc n = 5 * (t + 1) + 3) := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · subst ht
    rcases t with _ | t
    · exact Or.inr (Or.inl ⟨rfl, aa_zero, cc_even 0⟩)
    · exact Or.inr (Or.inr ⟨t, rfl, aa_even_succ t, cc_even (t + 1)⟩)
  · subst ht
    exact Or.inl ⟨t, rfl, aa_odd t, cc_odd t⟩

lemma bb_form (n : ℕ) : bb n = 5 * n + 1 + e n ∧ e n ≤ 1 := ⟨bb_eq n, e_le n⟩

lemma aa_mod (n : ℕ) : aa n % 5 = 1 ∨ aa n % 5 = 2 ∨ aa n % 5 = 4 := by
  rcases forms n with ⟨t, -, h1, -⟩ | ⟨-, h1, -⟩ | ⟨t, -, h1, -⟩
  · omega
  · omega
  · have := e_le (t + 1); omega

lemma bb_mod (n : ℕ) : bb n % 5 = 1 ∨ bb n % 5 = 2 := by
  obtain ⟨h1, h2⟩ := bb_form n; omega

lemma cc_mod (n : ℕ) : cc n % 5 = 0 ∨ cc n % 5 = 3 := by
  rcases forms n with ⟨t, -, -, h1⟩ | ⟨-, -, h1⟩ | ⟨t, -, -, h1⟩ <;> omega

lemma aa_ne_bb (m n : ℕ) : aa m ≠ bb n := by
  obtain ⟨hb, hbe⟩ := bb_form n
  rcases forms m with ⟨t, -, h1, -⟩ | ⟨-, h1, -⟩ | ⟨t, -, h1, -⟩
  · omega
  · intro h
    have hn : n = 0 := by omega
    subst hn; rw [e_zero] at hb; omega
  · intro h
    have he := e_le (t + 1)
    have hn : n = t + 1 := by omega
    subst hn; omega

/-- The counting predicate of A047218. -/
def P (k : ℕ) : Prop := k % 5 = 0 ∨ k % 5 = 3

instance : DecidablePred P := fun k => by unfold P; infer_instance

lemma count_step (m : ℕ) :
    Nat.count P (m + 1) = Nat.count P m + if m % 5 = 0 ∨ m % 5 = 3 then 1 else 0 := by
  rw [Nat.count_succ]; rfl

lemma count_five (t : ℕ) : Nat.count P (5 * t) = 2 * t ∧ Nat.count P (5 * t + 3) = 2 * t + 1 ∧
    Nat.count P (5 * t + 5) = 2 * t + 2 := by
  have step3 : ∀ s, Nat.count P (5 * s + 3) = Nat.count P (5 * s) + 1 := by
    intro s
    rw [count_step, count_step, count_step]
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  have step5 : ∀ s, Nat.count P (5 * s + 5) = Nat.count P (5 * s + 3) + 1 := by
    intro s
    rw [count_step, count_step]
    rw [if_pos (by omega), if_neg (by omega)]
  induction t with
  | zero =>
    have h3 := step3 0
    have h5 := step5 0
    simp only [Nat.mul_zero, Nat.zero_add, Nat.count_zero] at h3 h5
    refine ⟨Nat.count_zero _, ?_, ?_⟩
    · simpa using h3
    · simp only [Nat.mul_zero, Nat.zero_add]; omega
  | succ t ih =>
    have h0 : Nat.count P (5 * (t + 1)) = 2 * (t + 1) := by
      rw [show 5 * (t + 1) = 5 * t + 5 by ring, ih.2.2]; ring
    refine ⟨h0, ?_, ?_⟩
    · rw [step3, h0]
    · rw [step5, step3, h0]

lemma cc_A047218 (n : ℕ) : cc n = A047218 (n + 2) := by
  unfold A047218
  show cc n = Nat.nth P (n + 1)
  have hp : P (cc n) := cc_mod n
  rw [← Nat.nth_count hp]
  congr 1
  rcases forms n with ⟨t, ht, -, h1⟩ | ⟨ht, -, h1⟩ | ⟨t, ht, -, h1⟩
  · rw [h1, (count_five t).2.2]; omega
  · rw [h1, (count_five 0).2.1]; omega
  · rw [h1, (count_five (t + 1)).2.1]; omega

lemma cover (k : ℕ) (hk : 0 < k) : (∃ n, aa n = k) ∨ (∃ n, bb n = k) ∨ (∃ n, cc n = k) := by
  have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · refine Or.inr (Or.inr ⟨2 * (k / 5 - 1) + 1, ?_⟩)
    rw [cc_odd]; omega
  · rcases Nat.eq_zero_or_pos (k / 5) with hq | hq
    · exact Or.inl ⟨0, by rw [aa_zero]; omega⟩
    · obtain ⟨s, hs⟩ : ∃ s, k / 5 = s + 1 := ⟨k / 5 - 1, by omega⟩
      have ha := aa_even_succ s
      have hb := bb_eq (s + 1)
      have he := e_le (s + 1)
      unfold BB at hb
      rcases Nat.lt_or_ge (e (s + 1)) 1 with h0 | h0
      · refine Or.inr (Or.inl ⟨s + 1, ?_⟩); omega
      · refine Or.inl ⟨2 * (s + 1), ?_⟩; omega
  · rcases Nat.eq_zero_or_pos (k / 5) with hq | hq
    · refine Or.inr (Or.inl ⟨0, ?_⟩)
      rw [bb_eq]; unfold BB; rw [e_zero]; omega
    · obtain ⟨s, hs⟩ : ∃ s, k / 5 = s + 1 := ⟨k / 5 - 1, by omega⟩
      have ha := aa_even_succ s
      have hb := bb_eq (s + 1)
      have he := e_le (s + 1)
      unfold BB at hb
      rcases Nat.lt_or_ge (e (s + 1)) 1 with h0 | h0
      · refine Or.inl ⟨2 * (s + 1), ?_⟩; omega
      · refine Or.inr (Or.inl ⟨s + 1, ?_⟩); omega
  · refine Or.inr (Or.inr ⟨2 * (k / 5), ?_⟩)
    rw [cc_even]; omega
  · refine Or.inl ⟨2 * (k / 5) + 1, ?_⟩
    rw [aa_odd]; omega

lemma aa_succ (n : ℕ) : aa n < aa (n + 1) := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · subst ht
    rw [aa_odd]
    rcases t with _ | t
    · rw [aa_zero]; omega
    · have := aa_even_succ t; omega
  · subst ht
    have h1 := aa_even_succ t
    have he := e_le (t + 1)
    rw [aa_odd, show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
    omega

lemma bb_succ (n : ℕ) : bb n < bb (n + 1) := by
  obtain ⟨h1, h3⟩ := bb_form n
  obtain ⟨h2, h4⟩ := bb_form (n + 1)
  omega

lemma cc_succ (n : ℕ) : cc n < cc (n + 1) := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · subst ht; rw [cc_even, cc_odd]; omega
  · subst ht; rw [cc_odd, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, cc_even]; omega

lemma corr1 (n : ℕ) : 0 ≤ 2 * (aa n : ℤ) - 5 * n - 2 ∧ 2 * (aa n : ℤ) - 5 * n - 2 ≤ 2 := by
  rcases forms n with ⟨t, ht, h1, -⟩ | ⟨ht, h1, -⟩ | ⟨t, ht, h1, -⟩
  · subst ht; rw [h1]; push_cast; omega
  · subst ht; rw [h1]; norm_num
  · have he := e_le (t + 1)
    have h2 : (aa n : ℤ) + e (t + 1) = 5 * (t + 1) + 2 := by exact_mod_cast h1
    subst ht; push_cast at h2 ⊢; omega

lemma corr3 (n : ℕ) : 0 ≤ (bb n : ℤ) - 5 * n - 1 ∧ (bb n : ℤ) - 5 * n - 1 ≤ 1 := by
  obtain ⟨h1, h2⟩ := bb_form n
  have h3 : (bb n : ℤ) = 5 * n + 1 + e n := by exact_mod_cast h1
  have h4 : (e n : ℤ) ≤ 1 := by exact_mod_cast h2
  omega

lemma pos_all (n : ℕ) : 0 < aa n ∧ 0 < bb n ∧ 0 < cc n := by
  have h1 := aa_mod n
  have h2 := bb_mod n
  have h3 := cc_mod n
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (aa n) with h | h
    · rw [h] at h1; simp at h1
    · exact h
  · rcases Nat.eq_zero_or_pos (bb n) with h | h
    · rw [h] at h2; simp at h2
    · exact h
  · rcases forms n with ⟨t, -, -, h⟩ | ⟨-, -, h⟩ | ⟨t, -, -, h⟩ <;> omega

end OMA.A297469c2

open OMA.A297469c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a297469_c2.main := by
  refine ⟨main', fun n => cc_A047218 n, ⟨?_, fun k hk => cover k hk, ?_,
    strictMono_nat_of_lt_succ aa_succ, strictMono_nat_of_lt_succ bb_succ,
    strictMono_nat_of_lt_succ cc_succ⟩, ⟨aa_mod, bb_mod⟩, ⟨corr1, corr3⟩⟩
  · exact pos_all
  · intro m n
    refine ⟨aa_ne_bb m n, ?_, ?_⟩
    · have := aa_mod m; have := cc_mod n; omega
    · have := bb_mod m; have := cc_mod n; omega
