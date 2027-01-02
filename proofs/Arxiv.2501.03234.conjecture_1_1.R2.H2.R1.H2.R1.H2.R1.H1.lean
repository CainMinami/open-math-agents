import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1_H2_R1

/-
The inequality for every integer from 301 through 600, hence for every prime in that window.
Summation follows the binary splitting used for the primes at most 300.
One satisfying prime is p = 307.
-/

namespace OMA.P_Arxiv_2501_03234_p301_600

open Finset

private lemma neg_one_pow_eq (m : ℕ) : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    rw [if_pos hmod, ← two_mul, pow_mul]
    norm_num
  · have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
    rw [if_neg hmod, pow_succ, pow_mul]
    norm_num

private def sumIntBin (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, len => if len = 0 then 0 else f lo
  | d + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then f lo
    else
      let h := len / 2
      sumIntBin f d lo h + sumIntBin f d (lo + h) (len - h)

private lemma sumIntBin_eq (f : ℕ → ℤ) : ∀ d lo len, len ≤ 2 ^ d →
    sumIntBin f d lo len = ∑ i ∈ Ico lo (lo + len), f i
  | 0, lo, len, hle => by
    have h01 : len = 0 ∨ len = 1 := by simp at hle; omega
    rcases h01 with rfl | rfl
    · simp [sumIntBin]
    · simp only [sumIntBin, if_neg (by omega : (1 : ℕ) ≠ 0)]
      have hset : Ico lo (lo + 1) = {lo} := by
        ext x; simp only [mem_Ico, mem_singleton]; omega
      rw [hset, sum_singleton]
  | d + 1, lo, len, hle => by
    by_cases h0 : len = 0
    · subst h0; simp [sumIntBin]
    · by_cases h1 : len = 1
      · subst h1
        rw [sumIntBin, if_neg h0, if_pos rfl]
        have hset : Ico lo (lo + 1) = {lo} := by
          ext x; simp only [mem_Ico, mem_singleton]; omega
        rw [hset, sum_singleton]
      · simp only [sumIntBin, if_neg h0, if_neg h1]
        set h := len / 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        have hh1 : h ≤ 2 ^ d := by omega
        have hh2 : len - h ≤ 2 ^ d := by omega
        rw [sumIntBin_eq f d lo h hh1, sumIntBin_eq f d (lo + h) (len - h) hh2]
        have hadd : lo + h + (len - h) = lo + len := by omega
        rw [hadd]
        have hunion : Ico lo (lo + len) = Ico lo (lo + h) ∪ Ico (lo + h) (lo + len) := by
          ext x; simp only [mem_union, mem_Ico]; omega
        have hdisj : Disjoint (Ico lo (lo + h)) (Ico (lo + h) (lo + len)) := by
          rw [disjoint_left]
          intro x hx1 hx2
          simp only [mem_Ico] at hx1 hx2; omega
        rw [hunion, sum_union hdisj]

private def innerSumB (p a : ℕ) : ℤ :=
  sumIntBin (fun j => if (a * j / (p % a)) % 2 = 0 then 1 else -1) 10 1 (p % a - 1)

private def term1B (p a : ℕ) : ℤ :=
  if a % 2 = 1 ∧ 2 * a < p then (if 3 ≤ p / a then innerSumB p a else 0) else 0

private def term2B (p a : ℕ) : ℤ :=
  if a % 2 = 1 then ((p / a : ℕ) : ℤ) else 0

private def exprB (p : ℕ) : ℤ :=
  5 * sumIntBin (term1B p) 10 3 (p - 3) + sumIntBin (term2B p) 10 1 (p - 1)

private lemma exprB_eq (p : ℕ) (h2 : 2 < p) (hle : p ≤ 600) :
    exprB p =
      5 * (∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2 * a < p)).filter
            (fun a => 3 ≤ p / a),
            ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) +
        ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
  unfold exprB
  have hs1 : sumIntBin (term1B p) 10 3 (p - 3) =
      ∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2 * a < p)).filter (fun a => 3 ≤ p / a),
        ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a)) := by
    rw [sumIntBin_eq (term1B p) 10 3 (p - 3) (by omega)]
    rw [show 3 + (p - 3) = p by omega]
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro a ha
    have ha_lt : a < p := (mem_Ico.mp ha).2
    have hrem_le : p % a - 1 ≤ 2 ^ 10 := by
      have : p % a ≤ p := Nat.mod_le p a
      omega
    unfold term1B innerSumB
    have hodd_iff : (a % 2 = 1 ∧ 2 * a < p) ↔ (Odd a ∧ 2 * a < p) := by
      rw [Nat.odd_iff]
    by_cases hcond1 : a % 2 = 1 ∧ 2 * a < p
    · rw [if_pos hcond1, if_pos (hodd_iff.mp hcond1)]
      by_cases hcond2 : 3 ≤ p / a
      · rw [if_pos hcond2, if_pos hcond2]
        rw [sumIntBin_eq _ 10 1 (p % a - 1) hrem_le]
        have hico : Ico 1 (1 + (p % a - 1)) = Ico 1 (p % a) := by
          ext x; simp only [mem_Ico]; omega
        rw [hico]
        apply sum_congr rfl
        intro j _
        exact (neg_one_pow_eq (a * j / (p % a))).symm
      · rw [if_neg hcond2, if_neg hcond2]
    · rw [if_neg hcond1]
      have hnot : ¬ (Odd a ∧ 2 * a < p) := fun h => hcond1 (hodd_iff.mpr h)
      rw [if_neg hnot]
  have hs2 : sumIntBin (term2B p) 10 1 (p - 1) =
      ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
    rw [sumIntBin_eq (term2B p) 10 1 (p - 1) (by omega)]
    rw [show 1 + (p - 1) = p by omega, sum_filter]
    apply sum_congr rfl
    intro a _
    unfold term2B
    by_cases ho : a % 2 = 1
    · rw [if_pos ho, if_pos (Nat.odd_iff.mpr ho)]
    · rw [if_neg ho, if_neg (fun h => ho (Nat.odd_iff.mp h))]
  rw [hs1, hs2]

private def checkAll : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 => decide (0 ≤ exprB p) && checkAll (p + 1) k

private lemma checkAll_sound : ∀ lo len, checkAll lo len = true →
    ∀ p, lo ≤ p → p < lo + len → 0 ≤ exprB p
  | _, 0, _, _, h1, h2 => by omega
  | lo, len + 1, hc, p, h1, h2 => by
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hpeq : p = lo
    · subst hpeq; exact hc.1
    · exact checkAll_sound (lo + 1) len hc.2 p (by omega) (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_0 : checkAll 301 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_1 : checkAll 311 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_2 : checkAll 321 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_3 : checkAll 331 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_4 : checkAll 341 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_5 : checkAll 351 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_6 : checkAll 361 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_7 : checkAll 371 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_8 : checkAll 381 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_9 : checkAll 391 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_10 : checkAll 401 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_11 : checkAll 411 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_12 : checkAll 421 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_13 : checkAll 431 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_14 : checkAll 441 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_15 : checkAll 451 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_16 : checkAll 461 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_17 : checkAll 471 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_18 : checkAll 481 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_19 : checkAll 491 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_20 : checkAll 501 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_21 : checkAll 511 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_22 : checkAll 521 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_23 : checkAll 531 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_24 : checkAll 541 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_25 : checkAll 551 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_26 : checkAll 561 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_27 : checkAll 571 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_28 : checkAll 581 10 = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma chk_29 : checkAll 591 10 = true := by decide

theorem solve :
    OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ hgt
  rw [← exprB_eq p hgt hhi]
  by_cases h0 : p < 311
  · exact checkAll_sound 301 10 chk_0 p (by omega) (by omega)
  ·
    by_cases h1 : p < 321
    · exact checkAll_sound 311 10 chk_1 p (by omega) (by omega)
    ·
      by_cases h2 : p < 331
      · exact checkAll_sound 321 10 chk_2 p (by omega) (by omega)
      ·
        by_cases h3 : p < 341
        · exact checkAll_sound 331 10 chk_3 p (by omega) (by omega)
        ·
          by_cases h4 : p < 351
          · exact checkAll_sound 341 10 chk_4 p (by omega) (by omega)
          ·
            by_cases h5 : p < 361
            · exact checkAll_sound 351 10 chk_5 p (by omega) (by omega)
            ·
              by_cases h6 : p < 371
              · exact checkAll_sound 361 10 chk_6 p (by omega) (by omega)
              ·
                by_cases h7 : p < 381
                · exact checkAll_sound 371 10 chk_7 p (by omega) (by omega)
                ·
                  by_cases h8 : p < 391
                  · exact checkAll_sound 381 10 chk_8 p (by omega) (by omega)
                  ·
                    by_cases h9 : p < 401
                    · exact checkAll_sound 391 10 chk_9 p (by omega) (by omega)
                    ·
                      by_cases h10 : p < 411
                      · exact checkAll_sound 401 10 chk_10 p (by omega) (by omega)
                      ·
                        by_cases h11 : p < 421
                        · exact checkAll_sound 411 10 chk_11 p (by omega) (by omega)
                        ·
                          by_cases h12 : p < 431
                          · exact checkAll_sound 421 10 chk_12 p (by omega) (by omega)
                          ·
                            by_cases h13 : p < 441
                            · exact checkAll_sound 431 10 chk_13 p (by omega) (by omega)
                            ·
                              by_cases h14 : p < 451
                              · exact checkAll_sound 441 10 chk_14 p (by omega) (by omega)
                              ·
                                by_cases h15 : p < 461
                                · exact checkAll_sound 451 10 chk_15 p (by omega) (by omega)
                                ·
                                  by_cases h16 : p < 471
                                  · exact checkAll_sound 461 10 chk_16 p (by omega) (by omega)
                                  ·
                                    by_cases h17 : p < 481
                                    · exact checkAll_sound 471 10 chk_17 p (by omega) (by omega)
                                    ·
                                      by_cases h18 : p < 491
                                      · exact checkAll_sound 481 10 chk_18 p (by omega) (by omega)
                                      ·
                                        by_cases h19 : p < 501
                                        · exact checkAll_sound 491 10 chk_19 p (by omega) (by omega)
                                        ·
                                          by_cases h20 : p < 511
                                          · exact checkAll_sound 501 10 chk_20 p (by omega) (by omega)
                                          ·
                                            by_cases h21 : p < 521
                                            · exact checkAll_sound 511 10 chk_21 p (by omega) (by omega)
                                            ·
                                              by_cases h22 : p < 531
                                              · exact checkAll_sound 521 10 chk_22 p (by omega) (by omega)
                                              ·
                                                by_cases h23 : p < 541
                                                · exact checkAll_sound 531 10 chk_23 p (by omega) (by omega)
                                                ·
                                                  by_cases h24 : p < 551
                                                  · exact checkAll_sound 541 10 chk_24 p (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : p < 561
                                                    · exact checkAll_sound 551 10 chk_25 p (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : p < 571
                                                      · exact checkAll_sound 561 10 chk_26 p (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : p < 581
                                                        · exact checkAll_sound 571 10 chk_27 p (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : p < 591
                                                          · exact checkAll_sound 581 10 chk_28 p (by omega) (by omega)
                                                          ·
                                                            exact checkAll_sound 591 10 chk_29 p (by omega) (by omega)

end OMA.P_Arxiv_2501_03234_p301_600

theorem OMA.solution :
    OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2501_03234_p301_600.solve

