import OMAReductions.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a231635.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @huurou
-- Credit: @parton69 for the interval 401 to 799 and the factorial coprimality test.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407944
-- Uses: @walterreade for the interval, @pRizz and @yuka30240 for the reduction.
-- Source: https://oeis.org/A231635 (Zhi-Wei Sun, part (i), minus sign).
-- Mauro Fiorentini reported finite numerical checks of the original conjecture.
-- @ckpxgfnksd-max also proposed taking m = n in plan #3367612.

-- 奇数n = 801 + 2iに対応するkを順に並べる。すべての行でm = nを選べる。
private def choices : List ℕ :=
  [2, 2, 4, 2, 2, 3, 2, 9, 3, 4, 2, 3, 14, 8, 3, 2, 5, 4, 2, 12,
   4, 7, 9, 3, 2, 2, 3, 11, 2, 9, 8, 2, 6, 8, 2, 4, 2, 9, 3, 2,
   3, 6, 11, 5, 3, 2, 8, 6, 2, 3, 3, 2, 6, 3, 5, 9, 3, 4, 3, 4,
   7, 6, 9, 4, 3, 9, 2, 6, 3, 2, 2, 3, 11, 2, 3, 5, 2, 4, 5, 2,
   13, 5, 14, 4, 2, 3, 3, 79, 2, 3, 4, 3, 4, 4, 2, 3, 8, 41, 13, 2,
   2, 3, 4, 3, 4, 2, 5, 6, 2, 8, 6, 16, 6, 4, 2, 3, 3, 14, 2, 4,
   5, 2, 9, 2, 3, 6, 7, 9, 4, 2, 5, 10, 4, 2, 4, 2, 2, 4, 7, 2,
   6, 2, 6, 3, 4, 8, 6, 4, 9, 10, 5, 3, 24, 7, 2, 3, 2, 6, 4, 5,
   2, 3, 4, 3, 6, 4, 3, 4, 2, 2, 3, 2, 6, 10, 2, 2, 3, 4, 2, 3,
   5, 8, 4, 4, 2, 7, 2, 6, 4, 5, 2, 3, 4, 8, 3, 2, 2, 19, 2, 2,
   3, 17, 6, 9, 11, 2, 12, 16, 17, 9, 2, 2, 31, 7, 3, 6, 7, 11, 3, 2,
   2, 3, 19, 23, 6, 4, 6, 4, 4, 3, 6, 2, 26, 4, 4, 3, 7, 11, 2, 4,
   2, 5, 6, 17, 8, 3, 7, 26, 3, 2, 8, 15, 49, 2, 3, 2, 2, 6, 20, 2,
   9, 11, 14, 7, 5, 2, 3, 4, 3, 3, 2, 3, 21, 2, 2, 4, 7, 6, 10, 2,
   3, 3, 4, 2, 7, 5, 2, 4, 2, 2, 3, 7, 6, 4, 8, 2, 10, 4, 2, 7,
   2, 2, 21, 13, 3, 6, 5, 9, 3, 2, 2, 3, 4, 3, 6, 2, 2, 6, 5, 6,
   6, 25, 9, 7, 4, 2, 3, 14, 2, 7, 2, 6, 4, 4, 3, 4, 8, 11, 3, 2,
   2, 6, 4, 2, 3, 8, 11, 6, 5, 8, 3, 2, 9, 4, 7, 3, 6, 4, 5, 3,
   2, 2, 21, 2, 6, 3, 2, 6, 4, 5, 6, 6, 4, 2, 3, 8, 3, 4, 2, 11,
   3, 2, 11, 3, 8, 2, 10, 11, 3, 4, 5, 6, 4, 2, 5, 7, 2, 6, 22, 4]

-- 候補の素数が267²未満なので、266!と互いに素なら平方根以下の約数は1だけ。
private theorem certificate {p : ℕ} (h : 2 ≤ p ∧ p < 267 * 267 ∧ p.Coprime (Nat.factorial 266)) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdp
  have bound : Nat.sqrt p < 267 := Nat.sqrt_lt.mpr h.2.1
  have hdF : d ∣ Nat.factorial 266 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes h.2.2 hdp hdF
  omega

private def good (n k : ℕ) : Bool :=
  let p := k * (n - k) - 1
  decide (2 ≤ k ∧ k ≤ 79 ∧ 2 * k ≤ n ∧ k.Coprime n ∧
          2 ≤ p ∧ p < 267 * 267 ∧ p.Coprime (Nat.factorial 266))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem smallChoices :
    ∀ q : Fin 400, good (801 + 2*q.val) (choices.getD q.val 0) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd _ _
  let q : Fin 400 := ⟨(n-801)/2, by omega⟩
  have hn : n = 801 + 2*q.val := by simp only [q]; omega
  have h := smallChoices q
  rw [← hn] at h
  simp only [good, decide_eq_true_eq] at h
  refine ⟨n, dvd_refl n, choices.getD q.val 0, h.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [Nat.div_self (by omega : 0 < n), one_mul]
  exact certificate h.2.2.2.2
