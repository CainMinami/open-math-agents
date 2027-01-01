import OMAReductions.R_mo_336352_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @parton69
-- Credit: @jarrettbranch (statement), @strickvl (divisor criterion), @walterreade (interval).
-- Source: https://mathoverflow.net/questions/336352
-- Source: https://lefttosolve.com/r/191620
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/417441 (our earlier audit).
-- Prior numerical work on the equation by @nijv, @AbelCz and @isaiahadams7
-- in notes #558277, #1565868 and #3006441. See also mo-336352.R1.H2.R1.H2.R1
-- for a different criterion involving c. The triples below were computed independently.

namespace OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1

-- We prove a uniform strengthening, including when a prime certificate is
-- available. Each row for n = 3i supplies b ≤ 18, d and a proper factor of d.
-- The last row check forces the exact length of each block.
private def audit (stop : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | k, [] => decide (k = stop)
  | k, p :: ps =>
    decide (0 < p.1 ∧ p.1 ≤ 18 ∧ 1 < p.2.2 ∧ p.2.2 < p.2.1 ∧
      p.2.1 % p.2.2 = 0 ∧ ((3*k)^2+p.1) % p.2.1 = 0 ∧
      (p.2.1+p.1) % (4*p.1-1) = 0) && audit stop (k+1) ps

private def Bounded (i : ℕ) : Prop :=
  ∃ b d : ℕ, 0 < b ∧ b ≤ 18 ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ (3*i)^2+b ∧ (4*b-1) ∣ d+b

private lemma sound (stop : ℕ) (ps : List (ℕ × ℕ × ℕ)) (k : ℕ)
    (h : audit stop k ps = true) (i : ℕ) (lo : k ≤ i) (hi : i < stop) :
    Bounded i := by
  induction ps generalizing k with
  | nil =>
    simp only [audit, decide_eq_true_eq] at h
    omega
  | cons p ps ih =>
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb, hmax, hf, hlt, hdiv, h₁, h₂⟩, rest⟩
    by_cases eq : k = i
    · subst k
      have hd : p.2.2 ∣ p.2.1 := Nat.dvd_iff_mod_eq_zero.mpr hdiv
      have hc : ¬ p.2.1.Prime := by
        intro hp
        rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
      exact ⟨p.1, p.2.1, hb, hmax, by omega, hc, Nat.dvd_iff_mod_eq_zero.mpr h₁,
        Nat.dvd_iff_mod_eq_zero.mpr h₂⟩
    · exact ih (k+1) rest (by omega)

private lemma block401 (i : ℕ) (lo : 401 ≤ i) (hi : i < 426) : Bounded i := by
  refine sound 426 [
    (3, 52, 2), (4, 26, 2), (1, 122, 2), (4, 26, 2), (5, 14, 2),
    (18, 17874, 2), (5, 14, 2), (4, 866, 2), (1, 26, 2), (12, 129, 3),
    (9, 26, 2), (2, 166, 2), (1, 194, 2), (4, 116, 2), (18, 8289, 3),
    (1, 905, 5), (2, 187, 11), (2, 166, 2), (5, 14, 2), (2, 82, 2),
    (5, 14, 2), (16, 2378, 2), (1, 26, 2), (16, 2000, 2), (7, 74, 2)] 401 ?_ i lo hi
  decide +kernel

private lemma block426 (i : ℕ) (lo : 426 ≤ i) (hi : i < 451) : Bounded i := by
  refine sound 451 [
    (2, 194, 2), (3, 52, 2), (4, 26, 2), (13, 38, 2), (4, 26, 2),
    (1, 50, 2), (3, 1119, 3), (5, 14, 2), (4, 626, 2), (5, 14, 2),
    (1, 65, 5), (9, 26, 2), (4, 356, 2), (1, 290, 2), (3, 129, 3),
    (1, 1010, 2), (8, 178, 2), (3, 206, 2), (3, 679, 7), (13, 38, 2),
    (6, 155, 5), (5, 14, 2), (8, 178, 2), (5, 14, 2), (12, 129, 3)] 426 ?_ i lo hi
  decide +kernel

private lemma block451 (i : ℕ) (lo : 451 ≤ i) (hi : i < 476) : Bounded i := by
  refine sound 476 [
    (3, 74, 2), (4, 356, 2), (3, 52, 2), (4, 26, 2), (9, 306, 2),
    (4, 26, 2), (3, 52, 2), (15, 339, 3), (17, 111538, 2), (8, 209, 11),
    (5, 14, 2), (18, 7011, 3), (5, 14, 2), (1, 305, 5), (1, 2042, 2),
    (10, 3773, 7), (13, 38, 2), (12, 5299, 7), (1, 50, 2), (6, 6434, 2),
    (8, 209, 11), (4, 116, 2), (9, 26, 2), (1, 65, 5), (5, 14, 2)] 451 ?_ i lo hi
  decide +kernel

private lemma block476 (i : ℕ) (lo : 476 ≤ i) (hi : i < 501) : Bounded i := by
  refine sound 501 [
    (6, 3030, 2), (5, 14, 2), (4, 2036, 2), (3, 52, 2), (4, 26, 2),
    (1, 50, 2), (4, 26, 2), (13, 38, 2), (6, 155, 5), (2, 187, 11),
    (13, 1007, 19), (1, 26, 2), (1, 2249, 13), (5, 14, 2), (6, 638, 2),
    (5, 14, 2), (13, 1211, 7), (12, 129, 3), (9, 831, 3), (6, 4249, 7),
    (12, 129, 3), (9, 306, 2), (12, 364, 2), (9, 26, 2), (1, 221, 13)] 476 ?_ i lo hi
  decide +kernel

private lemma block501 (i : ℕ) (lo : 501 ≤ i) (hi : i < 526) : Bounded i := by
  refine sound 526 [
    (1, 26, 2), (2, 82, 2), (5, 14, 2), (12, 4218, 2), (5, 14, 2),
    (4, 26, 2), (2, 803, 11), (4, 26, 2), (3, 52, 2), (10, 16370, 2),
    (3, 74, 2), (9, 481, 13), (1, 26, 2), (1, 65, 5), (9, 26, 2),
    (1, 185, 5), (5, 14, 2), (2, 187, 11), (5, 14, 2), (1, 629, 17),
    (13, 38, 2), (4, 296, 2), (9, 306, 2), (12, 364, 2), (9, 26, 2)] 501 ?_ i lo hi
  decide +kernel

private lemma block526 (i : ℕ) (lo : 526 ≤ i) (hi : i < 551) : Bounded i := by
  refine sound 551 [
    (1, 65, 5), (1, 26, 2), (3, 1141, 7), (3, 359796, 2), (4, 116, 2),
    (5, 14, 2), (4, 26, 2), (5, 14, 2), (4, 26, 2), (3, 52, 2),
    (12, 129, 3), (7, 74, 2), (3, 18741, 3), (1, 26, 2), (10, 185, 5),
    (9, 26, 2), (4, 1256, 2), (13, 38, 2), (2, 194, 2), (5, 14, 2),
    (6, 155, 5), (5, 14, 2), (3, 481, 13), (3, 129, 3), (10, 6230, 2)] 526 ?_ i lo hi
  decide +kernel

private lemma block551 (i : ℕ) (lo : 551 ≤ i) (hi : i < 576) : Bounded i := by
  refine sound 576 [
    (9, 26, 2), (3, 723, 3), (1, 26, 2), (4, 1796, 2), (1, 95594, 2),
    (1, 545, 5), (3, 52, 2), (4, 26, 2), (5, 14, 2), (4, 26, 2),
    (5, 14, 2), (9, 3141, 3), (5, 698, 2), (2, 82, 2), (1, 26, 2),
    (1, 65, 5), (9, 26, 2), (12, 364, 2), (1, 50, 2), (10, 185, 5),
    (1, 170, 2), (4, 116, 2), (5, 14, 2), (8, 209, 11), (5, 14, 2)] 551 ?_ i lo hi
  decide +kernel

private lemma block576 (i : ℕ) (lo : 576 ≤ i) (hi : i < 601) : Bounded i := by
  refine sound 601 [
    (16, 2000, 2), (9, 26, 2), (2, 166, 2), (1, 26, 2), (8, 674, 2),
    (13, 38, 2), (12, 129, 3), (3, 52, 2), (4, 26, 2), (3, 74, 2),
    (4, 26, 2), (5, 14, 2), (4, 116, 2), (5, 14, 2), (9, 348101, 13),
    (1, 26, 2), (3, 129, 3), (9, 26, 2), (1, 185, 5), (11, 118, 2),
    (16, 2756, 2), (13, 38, 2), (10, 41798, 2), (3, 74, 2), (16, 10946, 2)] 576 ?_ i lo hi
  decide +kernel

private lemma block601 (i : ℕ) (lo : 601 ≤ i) (hi : i < 626) : Bounded i := by
  refine sound 626 [
    (5, 14, 2), (4, 146, 2), (5, 14, 2), (1, 65, 5), (1, 26, 2),
    (1, 125, 5), (1, 194, 2), (4, 665396, 2), (3, 52, 2), (4, 26, 2),
    (7, 74, 2), (4, 26, 2), (3, 52, 2), (9, 831, 3), (5, 14, 2),
    (4, 356, 2), (5, 14, 2), (1, 533, 13), (9, 26, 2), (8, 178, 2),
    (6, 385, 5), (12, 129, 3), (6, 753, 3), (13, 1313, 13), (12, 129, 3)] 601 ?_ i lo hi
  decide +kernel

private lemma block626 (i : ℕ) (lo : 626 ≤ i) (hi : i < 651) : Bounded i := by
  refine sound 651 [
    (8, 178, 2), (1, 74, 2), (12, 1492, 2), (5, 14, 2), (4, 116, 2),
    (5, 14, 2), (2, 278, 2), (3, 294, 2), (3, 217, 7), (13, 38, 2),
    (4, 26, 2), (2, 187, 11), (4, 26, 2), (3, 52, 2), (10, 8102, 2),
    (3, 228, 2), (4, 741896, 2), (5, 14, 2), (1, 65, 5), (5, 14, 2),
    (2, 82, 2), (7, 74, 2), (3, 327, 3), (3, 206, 2), (2, 614, 2)] 626 ?_ i lo hi
  decide +kernel

private lemma block651 (i : ℕ) (lo : 651 ≤ i) (hi : i < 676) : Bounded i := by
  refine sound 676 [
    (3, 228, 2), (5, 1363, 29), (3, 723, 3), (1, 485, 5), (9, 26, 2),
    (1, 65, 5), (5, 14, 2), (6, 454, 2), (5, 14, 2), (3, 327, 3),
    (3, 52, 2), (4, 26, 2), (9, 131871, 3), (4, 26, 2), (3, 52, 2),
    (2, 82, 2), (9, 306, 2), (12, 129, 3), (1, 26, 2), (1, 221, 13),
    (5, 14, 2), (2, 187, 11), (5, 14, 2), (16, 425, 5), (9, 1671, 3)] 651 ?_ i lo hi
  decide +kernel

private lemma block676 (i : ℕ) (lo : 676 ≤ i) (hi : i < 701) : Bounded i := by
  refine sound 701 [
    (6, 2662, 2), (4, 221, 13), (3, 129, 3), (7, 128, 2), (8, 209, 11),
    (9, 26, 2), (4, 3656, 2), (1, 26, 2), (15, 339, 3), (5, 14, 2),
    (2, 9329, 19), (5, 14, 2), (4, 26, 2), (3, 228, 2), (4, 26, 2),
    (3, 52, 2), (1, 12209, 29), (9, 306, 2), (6, 155, 5), (1, 26, 2),
    (1, 65, 5), (9, 26, 2), (3, 129, 3), (5, 14, 2), (10, 1706, 2)] 676 ?_ i lo hi
  decide +kernel

private lemma block701 (i : ℕ) (lo : 701 ≤ i) (hi : i < 726) : Bounded i := by
  refine sound 726 [
    (5, 14, 2), (10, 116717, 19), (11, 118, 2), (4, 116, 2), (1, 74, 2),
    (12, 364, 2), (9, 26, 2), (12, 129, 3), (1, 26, 2), (12, 6098, 2),
    (13, 38, 2), (4, 146, 2), (5, 14, 2), (4, 26, 2), (5, 14, 2),
    (4, 26, 2), (3, 52, 2), (4, 386, 2), (1, 50, 2), (12, 5628, 2),
    (1, 26, 2), (9, 411, 3), (9, 26, 2), (4, 1466, 2), (10, 185, 5)] 701 ?_ i lo hi
  decide +kernel

private lemma block726 (i : ℕ) (lo : 726 ≤ i) (hi : i < 751) : Bounded i := by
  refine sound 751 [
    (4, 776, 2), (5, 14, 2), (2, 82, 2), (5, 14, 2), (12, 1304, 2),
    (1, 50, 2), (4, 241121, 41), (9, 26, 2), (1, 65, 5), (1, 26, 2),
    (12, 2667, 3), (1, 674, 2), (2, 194, 2), (3, 52, 2), (4, 26, 2),
    (5, 14, 2), (4, 26, 2), (5, 14, 2), (2, 166, 2), (1, 386, 2),
    (4, 116, 2), (1, 26, 2), (2, 82, 2), (9, 26, 2), (2, 166, 2)] 726 ?_ i lo hi
  decide +kernel

private lemma block751 (i : ℕ) (lo : 751 ≤ i) (hi : i < 776) : Bounded i := by
  refine sound 776 [
    (12, 129, 3), (3, 1339, 13), (3, 316, 2), (12, 129, 3), (5, 14, 2),
    (6, 155, 5), (5, 14, 2), (2, 278, 2), (9, 26, 2), (1, 1157, 13),
    (1, 26, 2), (4, 116, 2), (6, 32953, 31), (3, 129, 3), (3, 52, 2),
    (4, 26, 2), (7, 11792, 2), (4, 26, 2), (5, 14, 2), (16, 16994, 2),
    (5, 14, 2), (4, 1076, 2), (1, 26, 2), (1, 65, 5), (9, 26, 2)] 751 ?_ i lo hi
  decide +kernel

private lemma block776 (i : ℕ) (lo : 776 ≤ i) (hi : i < 801) : Bounded i := by
  refine sound 801 [
    (12, 364, 2), (3, 905594, 2), (18, 22418, 2), (1, 74, 2), (3, 9457, 7),
    (1, 50, 2), (16, 2756, 2), (5, 14, 2), (3, 129, 3), (5, 14, 2),
    (1, 65, 5), (1, 26, 2), (18, 68994, 2), (1, 170, 2), (12, 458, 2),
    (3, 52, 2), (4, 26, 2), (7, 128, 2), (4, 26, 2), (3, 52, 2),
    (4, 9866, 2), (5, 14, 2), (8, 178, 2), (5, 14, 2), (4, 8546, 2)] 776 ?_ i lo hi
  decide +kernel

private lemma interval (i : ℕ) (lo : 401 ≤ i) (hi : i < 801) : Bounded i := by
  by_cases h401 : i < 426
  · exact block401 i (by omega) h401
  by_cases h426 : i < 451
  · exact block426 i (by omega) h426
  by_cases h451 : i < 476
  · exact block451 i (by omega) h451
  by_cases h476 : i < 501
  · exact block476 i (by omega) h476
  by_cases h501 : i < 526
  · exact block501 i (by omega) h501
  by_cases h526 : i < 551
  · exact block526 i (by omega) h526
  by_cases h551 : i < 576
  · exact block551 i (by omega) h551
  by_cases h576 : i < 601
  · exact block576 i (by omega) h576
  by_cases h601 : i < 626
  · exact block601 i (by omega) h601
  by_cases h626 : i < 651
  · exact block626 i (by omega) h626
  by_cases h651 : i < 676
  · exact block651 i (by omega) h651
  by_cases h676 : i < 701
  · exact block676 i (by omega) h676
  by_cases h701 : i < 726
  · exact block701 i (by omega) h701
  by_cases h726 : i < 751
  · exact block726 i (by omega) h726
  by_cases h751 : i < 776
  · exact block751 i (by omega) h751
  exact block776 i (by omega) hi

end OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mo_336352_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_336352_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hm _
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨b, d, hb, _, hd, hc, div, congr⟩ := interval i (by omega) (by omega)
  exact ⟨b, d, hb, hd, hc, div, congr⟩
