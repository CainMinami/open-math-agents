import OMAReductions.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a238645.R1.H2.R1.H2.R1.H2.R1.H1
-- by @PythonProgrammer77: https://github.com/lefttosolve2/open-math-agents/pull/401665
-- That proof itself names:
--   Adapted from our check of prime ranks for A232465.

/-!
Zhi-Wei Sun, OEIS A238645, https://oeis.org/A238645.
For every odd n with 680 < n <= 1360 there is an odd prime p < 2n with p = 3 (mod 4)
for which Q((p-1)/2 * n) is prime, Q x being the number of squarefree numbers in [1, x].
Each witness prime is at most 659, x < 629^2, and Q(x) is evaluated by the divisor-balance
formula Q x = total x plus - total x minus; no value of the counting function is trusted.

Adapted from the proof of oeis-a238645.R1.H2.R1.H1.R1.H2.R1.H1 (where 341 <= n <= 1200)
by @AIandLabor: https://github.com/lefttosolve2/open-math-agents/pull/405788;
Credit: @azmiozgen for the Lean statement, @jarrettbranch, @Alewawa and @walterreade
for the reductions. The counting lemmas through `formula` and the `pc` prime check are
@bdolan02's, adapted there from @justinehler (PR #369347).
-/

namespace SquarefreeThree
open OMA.S_oeis_a238645

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a238645.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @bdolan02 for the counting lemmas through formula, adapted to a new cutoff.
-- The square-part and multiples lemmas were adapted there from @justinehler (PR #369347).
private def sqPart (m : ℕ) : ℕ := m.factorization.prod fun p e => p ^ (e / 2)

private lemma sqPart_pos {m : ℕ} (_hm : m ≠ 0) : 0 < sqPart m := by
  unfold sqPart; rw [Finsupp.prod]
  apply Finset.prod_pos; intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).pos _

private lemma dvd_sqPart_iff {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    d ∣ sqPart m ↔ d * d ∣ m := by
  have hsne : sqPart m ≠ 0 := Nat.ne_of_gt (sqPart_pos hm)
  rw [← Nat.factorization_le_iff_dvd hd hsne, ← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) hm]
  have hfact_sq : (sqPart m).factorization = m.factorization.mapRange (· / 2) (by omega) := by
    unfold sqPart
    rw [Finsupp.prod]
    rw [Nat.factorization_prod (S := m.factorization.support) (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · simp only [Finsupp.mem_support_iff, not_not] at hp
      simp only [Finsupp.mapRange_apply, hp, Nat.zero_div]
      apply Finset.sum_eq_zero; intro q hq
      have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hne : p ≠ q := fun he => by subst he; exact (Finsupp.mem_support_iff.mp hq) hp
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne hne]
  rw [hfact_sq, Nat.factorization_mul hd hd]
  simp only [Finsupp.le_def, Finsupp.add_apply, Finsupp.mapRange_apply]
  constructor <;> intro h p <;> have := h p <;> omega

private lemma sqPart_eq_one_iff {m : ℕ} (hm : m ≠ 0) : sqPart m = 1 ↔ Squarefree m := by
  constructor
  · intro h1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : p ∣ sqPart m := (dvd_sqPart_iff hm hp.ne_zero).mpr hdvd
    rw [h1] at this
    exact hp.not_dvd_one this
  · intro hsf
    by_contra hne
    have hgt : 1 < sqPart m := by have := sqPart_pos hm; omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt) with ⟨p, hp, hdvd⟩
    have hsq : p * p ∣ m := (dvd_sqPart_iff hm hp.ne_zero).mp hdvd
    have hu : IsUnit p := hsf p hsq
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    exact hp.ne_one h1

private lemma card_multiples_sq (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun m => d * d ∣ m)).card = x / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have heq : (Finset.Icc 1 x).filter (fun m => d * d ∣ m) =
      (Finset.Icc 1 (x / (d * d))).image (fun k => d * d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hm1
        exact absurd hm1 (by norm_num)
      · exact (Nat.le_div_iff_mul_le hd2).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd2).mp hkx
      linarith
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd2))]
  simp


-- Entries store d - 1, for d up to 628. Each weight is accounted for via its multiplicity.
private def plus : List ℕ := [
  0, 5, 9, 13, 14, 20, 21, 25, 32, 33, 34, 37,
  38, 45, 50, 54, 56, 57, 61, 64, 68, 73, 76, 81,
  84, 85, 86, 90, 92, 93, 94, 105, 110, 114, 117, 118,
  121, 122, 128, 132, 133, 140, 141, 142, 144, 145, 154, 157,
  158, 160, 165, 176, 177, 182, 184, 186, 193, 200, 201, 202,
  204, 205, 208, 209, 212, 213, 214, 216, 217, 218, 220, 225,
  234, 236, 246, 248, 252, 253, 258, 261, 264, 266, 273, 277,
  286, 290, 294, 297, 298, 300, 301, 302, 304, 308, 313, 318,
  320, 322, 325, 326, 328, 329, 333, 334, 338, 340, 345, 354,
  357, 361, 364, 370, 376, 380, 381, 385, 389, 390, 392, 393,
  394, 397, 402, 406, 410, 412, 414, 416, 421, 426, 436, 444,
  445, 446, 450, 452, 453, 457, 461, 465, 468, 470, 472, 477,
  480, 481, 484, 488, 492, 496, 500, 501, 504, 509, 510, 513,
  514, 516, 518, 525, 526, 532, 534, 536, 537, 541, 542, 544,
  545, 550, 552, 553, 558, 561, 564, 565, 569, 572, 578, 580,
  582, 585, 588, 590, 596, 610, 613, 621, 622, 625]

private def minus : List ℕ := [
  1, 2, 4, 6, 10, 12, 16, 18, 22, 28, 29, 30,
  36, 40, 41, 42, 46, 52, 58, 60, 65, 66, 69, 70,
  72, 77, 78, 82, 88, 96, 100, 101, 102, 104, 106, 108,
  109, 112, 113, 126, 129, 130, 136, 137, 138, 148, 150, 153,
  156, 162, 164, 166, 169, 172, 173, 178, 180, 181, 185, 189,
  190, 192, 194, 196, 198, 210, 221, 222, 226, 228, 229, 230,
  232, 237, 238, 240, 245, 250, 254, 256, 257, 262, 265, 268,
  270, 272, 276, 280, 281, 282, 284, 285, 289, 292, 306, 309,
  310, 312, 316, 317, 321, 330, 336, 344, 346, 348, 352, 353,
  356, 358, 365, 366, 369, 372, 373, 378, 382, 384, 388, 396,
  398, 400, 401, 405, 408, 409, 417, 418, 420, 425, 428, 429,
  430, 432, 433, 434, 437, 438, 441, 442, 448, 454, 456, 460,
  462, 464, 466, 469, 473, 478, 482, 486, 490, 493, 497, 498,
  502, 505, 508, 517, 520, 522, 529, 533, 540, 546, 554, 556,
  560, 562, 568, 570, 573, 576, 581, 586, 589, 592, 594, 597,
  598, 600, 601, 605, 606, 608, 609, 612, 614, 616, 617, 618,
  626]

private def hits (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if k % (a+1) = 0 then 1 else 0) + hits k l

private def total (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => x / ((a+1)*(a+1)) + total x l

private lemma total_eq (x : ℕ) (l : List ℕ) :
    total x l = ∑ m ∈ Finset.Icc 1 x, hits (sqPart m) l := by
  induction l with
  | nil => simp [total, hits]
  | cons a l ih =>
    simp only [total, hits, Finset.sum_add_distrib, ih]
    congr 1
    rw [← card_multiples_sq x (a+1) (by omega)]
    have e : ∀ m ∈ Finset.Icc 1 x, (if sqPart m % (a+1) = 0 then 1 else 0 : ℕ) =
        if (a+1)*(a+1) ∣ m then 1 else 0 := by
      intro m hm
      have hm' := (Finset.mem_Icc.mp hm).1
      simp only [← Nat.dvd_iff_mod_eq_zero, dvd_sqPart_iff (show m ≠ 0 by omega) (Nat.succ_ne_zero a)]
    rw [Finset.sum_congr rfl e]
    simp

private def balance (k : ℕ) : Bool :=
  hits k plus == hits k minus + (if k = 1 then 1 else 0)

set_option maxRecDepth 4096 in
private theorem balanced : (List.range' 1 628).all balance = true := by decide +kernel

private theorem formula {x : ℕ} (hx : x < 629 ^ 2) :
    total x plus = total x minus + Q x := by
  rw [total_eq, total_eq]
  have hQ : Q x = ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then 1 else 0 : ℕ) := by
    simp [Q]
  rw [hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hp := sqPart_pos hm0
  have hs : sqPart m * sqPart m ≤ m :=
    Nat.le_of_dvd hl ((dvd_sqPart_iff hm0 (Nat.ne_of_gt hp)).mp dvd_rfl)
  have hb : sqPart m < 629 := by nlinarith
  have h := List.all_eq_true.mp balanced (sqPart m)
    (by rw [List.mem_range']; exact ⟨sqPart m - 1, by omega, by omega⟩)
  simpa only [balance, beq_iff_eq, sqPart_eq_one_iff hm0] using h
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401642
-- Adapted from the check of prime ranks for A232465.
private def pc (n : ℕ) : Bool :=
  if n ≤ 600 then decide n.Prime
  else decide (n < 601*601 ∧ n.Coprime (Nat.factorial 600))

private lemma pc_sound {n : ℕ} (h : pc n = true) : n.Prime := by
  unfold pc at h
  split at h
  · exact of_decide_eq_true h
  · rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)] at h
    by_contra hnp
    have small := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have big := Nat.mul_self_le_mul_self (show 601 ≤ n.minFac by omega)
    rw [sq] at small
    omega

private def test3 (n p : ℕ) : Bool :=
  let x := (p-1) / 2 * n
  decide (p < 2*n ∧ p % 4 = 3 ∧ x < 629^2) && pc p &&
    pc (total x plus - total x minus)

private lemma test3_sound {n p : ℕ} (h : test3 n p = true) :
    p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime := by
  simp only [test3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, hx⟩, hp⟩, hq⟩ := h
  rw [formula hx, Nat.add_sub_cancel_left] at hq
  exact ⟨h1, h2, pc_sound hp, pc_sound hq⟩

-- A row holds the witness prime p in ten bits; rows walk the odd n only.
private def rows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, n, w => test3 n (w % 1024) && rows f (n+2) (w >>> 10)

private lemma rows_sound (f a w : ℕ) (ha : Odd a) (h : rows f a w = true) :
    ∀ n : ℕ, a ≤ n → n < a + 2*f → Odd n →
      ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime := by
  induction f generalizing a w with
  | zero => intro n lo hi _; omega
  | succ f ih =>
    rw [rows, Bool.and_eq_true] at h
    intro n lo hi hodd
    by_cases hn : n = a
    · subst hn
      exact ⟨_, test3_sound h.1⟩
    · have ha2 : Odd (a + 2) := by
        obtain ⟨i, hi'⟩ := ha
        exact ⟨i + 1, by omega⟩
      have hle : a + 2 ≤ n := by
        obtain ⟨i, hi'⟩ := ha
        obtain ⟨j, hj'⟩ := hodd
        omega
      exact ih (a+2) (w >>> 10) ha2 h.2 n hle (by omega) hodd

private theorem block681 : ∀ n : ℕ, 681 ≤ n → n < 761 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 681 0xc0302c0700c070ad7b0bc4f0bc0302c9704c170bc0300c3b05c0304c0725cef00c0302c0702c4705c0b01c0310c0302c13 (by decide) (by decide +kernel)

private theorem block761 : ∀ n : ℕ, 761 ≤ n → n < 841 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 761 0x13c3b02c0300c4301c5302c1f05c2b00c0b02c1722c0b00c4319c0322c0704c0710c0701c1304ca713c0b04c4701c2b0ac3b (by decide) (by decide +kernel)

private theorem block841 : ∀ n : ℕ, 841 ≤ n → n < 921 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 841 0x7c0b04c0701c1f07ca304c6700c0713cfb00c2b01c2f02c4f0ec5301c532cc7f0ec2b0bc0301e0b13c0b07c0729c0714c0b (by decide) (by decide +kernel)

private theorem block921 : ∀ n : ℕ, 921 ≤ n → n < 1001 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 921 0x6ec0304c0714c1300c0334c0713db700d0f11c2b05c4704c1f29ca707c5310c0b00c2f05cbf19c3b00c0b8ec1702c0300c0b (by decide) (by decide +kernel)

private theorem block1001 : ∀ n : ℕ, 1001 ≤ n → n < 1081 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 1001 0x7c2f00c3b05c2f31c033ec1f1fc0337c6b07c1301c6b11c1704c530ac130bc675fc0701c7f10c0300c0b00c3b0bcef05c13 (by decide) (by decide +kernel)

private theorem block1081 : ∀ n : ℕ, 1081 ≤ n → n < 1161 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 1081 0x13c4301c0304c170ec5301c0702c039dc136bc0713cd307c530bc2f14d4b01c0331c0b07c1314c0705cdf13c670ec1728c1f (by decide) (by decide +kernel)

private theorem block1161 : ∀ n : ℕ, 1161 ≤ n → n < 1241 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 1161 0xbc2f22c0705c4713c0702c0314c1300c2f07c0713c4f00e9302c2f02c0705c0b31c6700c5331c3b02c074cc0759c0304c0b (by decide) (by decide +kernel)

private theorem block1241 : ∀ n : ℕ, 1241 ≤ n → n < 1321 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 40 1241 0x4cb313c170ac0700c0701c1731c0b10c0352d1b02c1f01c1701c9710c4f13c0300c6b19c1728c0b13c5300c0302c6700c4f (by decide) (by decide +kernel)

private theorem block1321 : ∀ n : ℕ, 1321 ≤ n → n < 1361 → Odd n →
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime :=
  rows_sound 20 1321 0xc0700c7f10c0304c970ec0722c070ec3b00c4f00cdf0bc4f (by decide) (by decide +kernel)

theorem witness_exists (n : ℕ) (lo : 680 < n) (hi : n ≤ 1360) (hodd : Odd n) :
    ∃ p : ℕ, p < 2*n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime := by
  by_cases h681 : n < 761
  · exact block681 n (by omega) h681 hodd
  by_cases h761 : n < 841
  · exact block761 n (by omega) h761 hodd
  by_cases h841 : n < 921
  · exact block841 n (by omega) h841 hodd
  by_cases h921 : n < 1001
  · exact block921 n (by omega) h921 hodd
  by_cases h1001 : n < 1081
  · exact block1001 n (by omega) h1001 hodd
  by_cases h1081 : n < 1161
  · exact block1081 n (by omega) h1081 hodd
  by_cases h1161 : n < 1241
  · exact block1161 n (by omega) h1161 hodd
  by_cases h1241 : n < 1321
  · exact block1241 n (by omega) h1241 hodd
  exact block1321 n (by omega) (by omega) hodd

end SquarefreeThree

theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi hodd
  exact SquarefreeThree.witness_exists n lo hi hodd
