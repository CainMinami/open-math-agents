import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1

/-! Two short prime gaps certify a doubling beyond index 7880. -/
-- Credit: @sashaMSU

open OeisA167918

private lemma many : 7880 ≤ Nat.primeCounting 262144 := by
  have e := (Chebyshev.psi_ge 262144).trans (Chebyshev.psi_le_primeCounting_mul_log 262144)
  have lh : Real.log 262144 = 18 * Real.log 2 := by
    rw [show (262144 : ℝ) = 2^18 by norm_num, Real.log_pow]; norm_num
  have lh' : Real.log (262144 + 1) ≤ 19 * Real.log 2 := by
    convert Real.log_le_log (by norm_num : (0 : ℝ) < 262144 + 1)
      (by norm_num : (262144 : ℝ) + 1 ≤ 2^19) using 1
    rw [Real.log_pow]; norm_num
  norm_num only [Nat.cast_ofNat] at e
  norm_num at lh'
  rw [lh] at e
  by_contra! h
  have h' : (Nat.primeCounting 262144 : ℝ) < 7880 := by exact_mod_cast h
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith [mul_lt_mul_of_pos_right h' lp]

private lemma pairSum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (gap : ∀ r, p < r → r < q → ¬ Nat.Prime r) :
    S (Nat.primeCounting' p + 1) = p + q := by
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have a : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have b : Nat.nth Nat.Prime (Nat.primeCounting' q) = q := Nat.nth_count hq
  have ht : Nat.primeCounting' p < Nat.primeCounting' q := by
    apply inc.lt_iff_lt.mp
    rwa [a, b]
  have next : Nat.nth Nat.Prime (Nat.primeCounting' p + 1) = q := by
    refine le_antisymm ((inc.monotone ht).trans_eq b) (le_of_not_gt fun h => ?_)
    exact gap _ (a.symm.trans_lt (inc (Nat.lt_succ_self _))) h (Nat.prime_nth_prime _)
  simp only [S, P, Nat.add_sub_cancel, a, next]

private lemma firstDouble {n k : ℕ} (hn : 0 < n) (hs : S k = 2 * S n)
    (hk : 0 < k) : S (a n) = 2 * S n := by
  have mono {i j : ℕ} (hi : 0 < i) (h : i < j) : S i < S j := by
    have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    exact Nat.add_lt_add (inc (by omega : i-1 < j-1)) (inc (by omega : i+1-1 < j+1-1))
  have pos : 0 < S n := Nat.add_pos_left (Nat.prime_nth_prime _).pos _
  have lt : n < k := by
    by_contra! he
    rcases he.eq_or_lt with rfl | l
    · omega
    · have := mono hk l
      omega
  have least : IsLeast {j : ℕ | j > n ∧ S n ∣ S j} k := by
    refine ⟨⟨lt, by rw [hs]; exact dvd_mul_left _ _⟩, ?_⟩
    rintro j ⟨hj, hd⟩
    by_contra! hjk
    have h1 := mono hn hj
    have h2 := mono (hn.trans hj) hjk
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) (Nat.dvd_sub hd (dvd_refl _))
    omega
  rw [a, if_neg hn.ne', least.csInf_eq, hs]

private lemma witness {u v M : ℕ} (hm : M ≤ u)
    (one : S (u+1) = 263533 + 263537) (two : S (v+1) = 527069 + 527071) :
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ S (a n) = 2 * S n :=
  ⟨u+1, hm.trans (Nat.le_succ u), Nat.succ_pos _,
    firstDouble (Nat.succ_pos _) (two.trans (congrArg (2 * ·) one.symm)) (Nat.succ_pos _)⟩

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1.H1 := by
  intro M _ hM
  have big : 7880 ≤ Nat.primeCounting' 263533 :=
    many.trans (Nat.monotone_primeCounting' (by decide : 262144+1 ≤ 263533))
  have one := pairSum 263533 263537 (by norm_num) (by norm_num) (by decide)
    (by intro r h h'; interval_cases r <;> norm_num)
  have two := pairSum 527069 527071 (by norm_num) (by norm_num) (by decide)
    (by intro r h h'; interval_cases r; norm_num)
  exact witness (hM.trans big) one two
