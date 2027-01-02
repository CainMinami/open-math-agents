import OMAReductions.R_mo_372572_R1_H1_R1_H2_R1
open Nat (count nth)
open Finset

-- Step mo-372572.R1.H1.R1.H2.R1.H1
-- Credit: @charlesbreeze with GPT-6; @jarrettbranch (statement); @walterreade (parent);
-- @TurtlesMaster1 (finite prime-table method). Gemini Neon was asked for a draft.
-- Source: https://mathoverflow.net/questions/372572
-- Parent: https://lefttosolve.com/r/159854#reductions/mo-372572.R1.H1.R1.H2.R1.lean
-- Related proof: https://github.com/lefttosolve2/open-math-agents/blob/584b8dde9a7eab3905b9fc8e644c003649bf351d/proofs/mo-372572.R1.H1.R1.H1.lean

open OMA.S_mo_372572

private def primes63 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]

private def countP : ℕ → ℕ
  | 0 => 0
  | k + 1 => countP k + if k.Prime then 1 else 0

private lemma nat_count_eq_countP : ∀ k, count Nat.Prime k = countP k
  | 0 => by simp [Nat.count_zero, countP]
  | k + 1 => by
    rw [Nat.count_succ, countP, nat_count_eq_countP k]

private lemma countP_eq_of_not_prime (a : ℕ) :
    ∀ d, (∀ j < d, ¬ (a + j).Prime) → countP (a + d) = countP a
  | 0, _ => rfl
  | d + 1, h => by
    have hd : ¬ (a + d).Prime := h d (by omega)
    have ih := countP_eq_of_not_prime a d (fun j hj => h j (by omega))
    rw [show a + (d + 1) = (a + d) + 1 by omega, countP, if_neg hd, ih]
    omega

private lemma countP_step {a b : ℕ} (hab : a < b) (ha : a.Prime)
    (hmid : ∀ j < b - (a + 1), ¬ (a + 1 + j).Prime) :
    countP b = countP a + 1 := by
  have h1 : countP (a + 1) = countP a + 1 := by simp [countP, ha]
  have h2 := countP_eq_of_not_prime (a + 1) (b - (a + 1)) hmid
  rw [show a + 1 + (b - (a + 1)) = b by omega] at h2
  omega

private abbrev CheckStep (i : ℕ) : Prop :=
  (primes63.getD i 0).Prime ∧
  primes63.getD i 0 < primes63.getD (i + 1) 0 ∧
  ∀ j < primes63.getD (i + 1) 0 - (primes63.getD i 0 + 1), ¬ (primes63.getD i 0 + 1 + j).Prime

set_option maxHeartbeats 0 in
private lemma check_steps : ∀ i < 110, CheckStep i := by decide +kernel
private lemma prime_62 : (primes63.getD 110 0).Prime := by decide +kernel
private lemma countP_base : countP (primes63.getD 0 0) = 0 := by decide +kernel

private lemma countP_primes : ∀ i < 111, countP (primes63.getD i 0) = i
  | 0, _ => countP_base
  | i + 1, hi => by
    have hstep := check_steps i (by omega)
    have ih := countP_primes i (by omega)
    have h := countP_step hstep.2.1 hstep.1 hstep.2.2
    omega

set_option maxHeartbeats 0 in
private lemma p_eq_primes63 (i : ℕ) (hi : i < 111 := by omega) : p i = primes63.getD i 0 := by
  have hpq : (primes63.getD i 0).Prime := by
    by_cases h : i < 110
    · exact (check_steps i h).1
    · rw [show i = 110 by omega]
      exact prime_62
  have hc : count Nat.Prime (primes63.getD i 0) = i := by
    rw [nat_count_eq_countP, countP_primes i hi]
  unfold p
  have hnth := Nat.nth_count hpq
  rw [hc] at hnth
  exact hnth

private lemma p_ge_607 (i : ℕ) (hi : 110 ≤ i) : 607 ≤ p i := by
  have h62 : p 110 = 607 := p_eq_primes63 110
  have hmono : nth Nat.Prime 110 ≤ nth Nat.Prime i :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi
  change p 110 ≤ p i at hmono
  omega

set_option maxHeartbeats 0 in
private lemma lt_next_prime : ∀ i < 110, i < primes63.getD (i + 1) 0 := by decide +kernel

private abbrev f1c (n : ℕ) : ℕ :=
  ((range 110).filter fun i =>
    primes63.getD (i + 1) 0 ≤ n ∧ primes63.getD i 0 % 3 ≠ primes63.getD (i + 1) 0 % 3).card

private abbrev f2c (n : ℕ) : ℕ :=
  ((range 110).filter fun i =>
    primes63.getD (i + 1) 0 ≤ n ∧ primes63.getD i 0 % 3 = primes63.getD (i + 1) 0 % 3).card

private lemma f1_eq_f1c (n : ℕ) (hn : n ≤ 600) : f1 n = f1c n := by
  unfold f1 f1c
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hle, hne⟩
    have hi61 : i < 110 := by
      by_contra hge
      have h307 := p_ge_607 (i + 1) (by omega)
      omega
    rw [p_eq_primes63 (i + 1)] at hle hne
    rw [p_eq_primes63 i] at hne
    exact ⟨hi61, hle, hne⟩
  · rintro ⟨hi61, hle, hne⟩
    have hin : i < n := lt_of_lt_of_le (lt_next_prime i hi61) hle
    rw [p_eq_primes63 i, p_eq_primes63 (i + 1)]
    exact ⟨hin, hle, hne⟩

private lemma f2_eq_f2c (n : ℕ) (hn : n ≤ 600) : f2 n = f2c n := by
  unfold f2 f2c
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hle, heq⟩
    have hi61 : i < 110 := by
      by_contra hge
      have h307 := p_ge_607 (i + 1) (by omega)
      omega
    rw [p_eq_primes63 (i + 1)] at hle heq
    rw [p_eq_primes63 i] at heq
    exact ⟨hi61, hle, heq⟩
  · rintro ⟨hi61, hle, heq⟩
    have hin : i < n := lt_of_lt_of_le (lt_next_prime i hi61) hle
    rw [p_eq_primes63 i, p_eq_primes63 (i + 1)]
    exact ⟨hin, hle, heq⟩

theorem ckd1 (ν0 ν1 ν2 : _) (h : ∀ k < ν0, f2c (ν1 + k) ≤ f1c (ν2 + k) := by decide +kernel) :
    ∀ k < ν0, f2c (ν1 + k) ≤ f1c (ν2 + k) := h

private def chk_0 := ckd1 50 0 0
private def chk_1 := ckd1 50 50 50
private def chk_2 := ckd1 50 100 100
private def chk_3 := ckd1 50 150 150
private def chk_4 := ckd1 50 200 200
private def chk_5 := ckd1 50 250 250
private def chk_6 := ckd1 50 300 300
private def chk_7 := ckd1 50 350 350
private def chk_8 := ckd1 50 400 400
private def chk_9 := ckd1 50 450 450
private def chk_10 := ckd1 50 500 500
private def chk_11 := ckd1 50 550 550
private def chk_12 := ckd1 1 600 600

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_mo_372572_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hn
  rw [f1_eq_f1c n hn, f2_eq_f2c n hn]
  by_cases he : n = 600
  · subst n
    exact chk_12 0 (by decide)
  have hi : n / 50 < 12 := by omega
  have hr : n % 50 < 50 := by omega
  have heq : n / 50 * 50 + n % 50 = n := by omega
  have useChunk (i : ℕ) (hi : i < 12) : ∀ k < 50, f2c (i*50+k) ≤ f1c (i*50+k) := by
    interval_cases i
    · exact chk_0
    · exact chk_1
    · exact chk_2
    · exact chk_3
    · exact chk_4
    · exact chk_5
    · exact chk_6
    · exact chk_7
    · exact chk_8
    · exact chk_9
    · exact chk_10
    · exact chk_11
  simpa only [heq] using useChunk (n / 50) hi (n % 50) hr
