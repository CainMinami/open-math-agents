import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R3
import Mathlib

/-!
# Dyadic shifts of the parities of half prime gaps

Statement by The Formal Conjectures Authors (2025, Apache-2.0).
R1 by @marcusbuffett. R1.H2.R3, the small witnesses and the smoothed
character approach by @ProofLark (open-math-agents PR 334478, citing
Gilbreath Laboratory, Corollary 6). Prime counting after @ivillar's R1.H1.
Proof of this step and formalization by @deetilya.

A putative period gives a signed shift of the character on odd primes.
Abel summation then forces the smoothed prime contribution close to a
multiple of its unsigned mass. The square contribution is too large
for a zero mean and too small to cancel any nonzero mean.
-/

namespace GilH2
open Gilbreath

def Diff (N P : ℕ) : Prop := ∃ j : ℕ, j + P < N ∧
  d 1 (j + 1) / 2 % 2 ≠ d 1 (j + 1 + P) / 2 % 2

-- A prime above the cutoff is coprime to the factorial. Below the
-- next square, every composite has a prime divisor up to the cutoff.
def f17 : ℕ := 355687428096000
def f289 : ℕ := 207986607530614516434889573226252709222712518908365286496652422317405760295930638776430109826354519132675660433931363055910963871453772379754931444766652739192303201763588723618347593740385428725846122572271049818916876323493243976023302916666394540247449307010665731331903556896427962603583291932028351318888786128689538489086713005449989591695585446014805881310771610743578696897019623882572957311572603371048376255338230572538584588079078669943174850854858995580594914244562856410918607028520410684463210865874698240000000000000000000000000000000000000000000000000000000000000000000000

def primeB (n : ℕ) : Bool :=
  if n ≤ 17 then decide (Nat.Prime n)
  else if n ≤ 289 then Nat.gcd n f17 == 1
  else Nat.gcd n f289 == 1

theorem gcd_criterion {n h : ℕ} (hn : 2 ≤ n) (hlo : h < n)
    (hhi : n < (h + 1)^2) : Nat.gcd n h.factorial = 1 ↔ Nat.Prime n := by
  constructor
  · intro hcop
    have hfac := (Nat.coprime_factorial_iff (m := n) (n := h) (by omega)).mp hcop
    by_contra hcomp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    exact (not_le_of_gt hhi) ((Nat.pow_le_pow_left hfac 2).trans hs)
  · exact fun hp => hp.coprime_factorial_of_lt hlo

theorem fact17 : f17 = Nat.factorial 17 := by decide +kernel
theorem fact289 : f289 = Nat.factorial 289 := by decide +kernel

theorem primeB_true {n : ℕ} (hn : n ≤ 84099) :
    primeB n = true ↔ Nat.Prime n := by
  unfold primeB
  split
  · exact decide_eq_true_iff
  split
  · rw [beq_iff_eq, fact17]
    exact gcd_criterion (by omega) (by omega) (by norm_num; omega)
  · rw [beq_iff_eq, fact289]
    exact gcd_criterion (by omega) (by omega) (by norm_num; omega)

-- Count primes in [a, a+k). Each interval ends at a certified prime and
-- passes the count strictly below that endpoint to the next interval.
-- The checks are separate so that reduction can discard intermediate terms.
def seg (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seg a k + if primeB (a+k) then 1 else 0

def idx (z : ℕ) := z / 131072
def val (z : ℕ) := z % 131072

def chain (z : ℕ) : List ℕ → Bool
  | [] => true
  | w :: t => decide (val z < val w) && decide (val w ≤ 84099) && primeB (val w) &&
    (idx z + seg (val z) (val w - val z) == idx w) && chain w t

lemma seg_spec (a k : ℕ) (h : a+k ≤ 84099) :
    Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a + seg a k := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), seg]
    simp only [primeB_true (by omega : a+k ≤ 84099), Nat.add_assoc]

def Valid (z : ℕ) : Prop :=
  Nat.Prime (val z) ∧ Nat.count Nat.Prime (val z) = idx z

lemma chain_sound {z : ℕ} {l : List ℕ} (hz : Valid z) (hl : chain z l = true) :
    ∀ w ∈ l, Valid w := by
  induction l generalizing z with
  | nil => simp
  | cons x t ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    obtain ⟨⟨⟨⟨hlt, hb⟩, hp⟩, hc⟩, ht⟩ := hl
    have hx : Valid x := by
      refine ⟨(primeB_true hb).mp hp, ?_⟩
      have he := seg_spec (val z) (val x - val z) (by omega)
      rwa [Nat.add_sub_of_le hlt.le, hz.2, hc] at he
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx
    · exact ih hx ht w hw

lemma advance {a b : ℕ} (ha : Valid a) (hab : chain a [b] = true) : Valid b :=
  chain_sound ha hab b (by simp)

lemma at_cut {z : ℕ} (hz : Valid z) : Nat.nth Nat.Prime (idx z) = val z := by
  rw [← hz.2, Nat.nth_count hz.1]

-- The low 17 bits give the prime, the remaining bits its zero-based index.
lemma v2 : Valid 262149 := by
  change Nat.Prime 5 ∧ Nat.count Nat.Prime 5 = 2
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3 : Valid 393223 := advance v2 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4 : Valid 524299 := advance v3 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5 : Valid 655373 := advance v4 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6 : Valid 786449 := advance v5 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7 : Valid 917523 := advance v6 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v8 : Valid 1048599 := advance v7 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v15 : Valid 1966133 := advance v8 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v16 : Valid 2097211 := advance v15 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v18 : Valid 2359363 := advance v16 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v19 : Valid 2490439 := advance v18 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v35 : Valid 4587671 := advance v19 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v36 : Valid 4718749 := advance v35 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v67 : Valid 8782161 := advance v36 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v68 : Valid 8913243 := advance v67 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v130 : Valid 17040099 := advance v68 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v131 : Valid 17171175 := advance v130 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v258 : Valid 33818213 := advance v131 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v259 : Valid 33949305 := advance v258 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v386 : Valid 50596463 := advance v259 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v514 : Valid 67374699 := advance v386 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v516 : Valid 67636853 := advance v514 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v517 : Valid 67767933 := advance v516 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v642 : Valid 84153011 := advance v517 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v770 : Valid 100931301 := advance v642 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v898 : Valid 117709647 := advance v770 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1025 : Valid 134356971 := advance v898 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1026 : Valid 134488051 := advance v1025 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1154 : Valid 151266425 := advance v1026 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1282 : Valid 168044791 := advance v1154 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1410 : Valid 184823299 := advance v1282 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1538 : Valid 201601655 := advance v1410 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1666 : Valid 218380111 := advance v1538 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1794 : Valid 235158529 := advance v1666 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v1922 : Valid 251937015 := advance v1794 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2049 : Valid 268584419 := advance v1922 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2050 : Valid 268715503 := advance v2049 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2178 : Valid 285494029 := advance v2050 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2306 : Valid 302272443 := advance v2178 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2434 : Valid 319050949 := advance v2306 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2562 : Valid 335829437 := advance v2434 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2690 : Valid 352607859 := advance v2562 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2818 : Valid 369386497 := advance v2690 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v2946 : Valid 386164975 := advance v2818 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3074 : Valid 402943539 := advance v2946 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3202 : Valid 419722027 := advance v3074 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3330 : Valid 436500641 := advance v3202 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3458 : Valid 453279227 := advance v3330 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3586 : Valid 470057695 := advance v3458 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3714 : Valid 486836189 := advance v3586 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3842 : Valid 503614833 := advance v3714 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v3970 : Valid 520393351 := advance v3842 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4098 : Valid 537171973 := advance v3970 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4099 : Valid 537303049 := advance v4098 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4226 : Valid 553950513 := advance v4099 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4354 : Valid 570729115 := advance v4226 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4482 : Valid 587507567 := advance v4354 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4610 : Valid 604286201 := advance v4482 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4738 : Valid 621064887 := advance v4610 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4866 : Valid 637843513 := advance v4738 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v4994 : Valid 654622109 := advance v4866 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5122 : Valid 671400675 := advance v4994 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5250 : Valid 688179341 := advance v5122 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5378 : Valid 704957913 := advance v5250 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5506 : Valid 721736515 := advance v5378 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5634 : Valid 738515177 := advance v5506 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5762 : Valid 755293691 := advance v5634 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v5890 : Valid 772072251 := advance v5762 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6018 : Valid 788850835 := advance v5890 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6146 : Valid 805629519 := advance v6018 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6274 : Valid 822408225 := advance v6146 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6402 : Valid 839186785 := advance v6274 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6530 : Valid 855965553 := advance v6402 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6658 : Valid 872744197 := advance v6530 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6786 : Valid 889522763 := advance v6658 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v6914 : Valid 906301569 := advance v6786 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7042 : Valid 923080167 := advance v6914 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7170 : Valid 939858733 := advance v7042 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7298 : Valid 956637417 := advance v7170 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7426 : Valid 973416049 := advance v7298 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7554 : Valid 990194725 := advance v7426 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7682 : Valid 1006973337 := advance v7554 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7810 : Valid 1023752077 := advance v7682 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v7938 : Valid 1040530633 := advance v7810 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v8066 : Valid 1057309281 := advance v7938 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v8194 : Valid 1074088027 := advance v8066 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v8195 : Valid 1074219101 := advance v8194 (by decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma v8196 : Valid 1074350179 := advance v8195 (by decide +kernel)

lemma small {N e : ℕ} (hN : 9998 < N) (he : e ≤ 13) : Diff N (2^e) := by
  have q1 := Nat.nth_prime_one_eq_three
  have q2 := Nat.nth_prime_two_eq_five
  have q3 : Nat.nth Nat.Prime 3 = 7 := at_cut v3
  have q4 : Nat.nth Nat.Prime 4 = 11 := at_cut v4
  have q5 : Nat.nth Nat.Prime 5 = 13 := at_cut v5
  have q6 : Nat.nth Nat.Prime 6 = 17 := at_cut v6
  have q7 : Nat.nth Nat.Prime 7 = 19 := at_cut v7
  have q8 : Nat.nth Nat.Prime 8 = 23 := at_cut v8
  have q15 : Nat.nth Nat.Prime 15 = 53 := at_cut v15
  have q16 : Nat.nth Nat.Prime 16 = 59 := at_cut v16
  have q18 : Nat.nth Nat.Prime 18 = 67 := at_cut v18
  have q19 : Nat.nth Nat.Prime 19 = 71 := at_cut v19
  have q35 : Nat.nth Nat.Prime 35 = 151 := at_cut v35
  have q36 : Nat.nth Nat.Prime 36 = 157 := at_cut v36
  have q67 : Nat.nth Nat.Prime 67 = 337 := at_cut v67
  have q68 : Nat.nth Nat.Prime 68 = 347 := at_cut v68
  have q130 : Nat.nth Nat.Prime 130 = 739 := at_cut v130
  have q131 : Nat.nth Nat.Prime 131 = 743 := at_cut v131
  have q258 : Nat.nth Nat.Prime 258 = 1637 := at_cut v258
  have q259 : Nat.nth Nat.Prime 259 = 1657 := at_cut v259
  have q516 : Nat.nth Nat.Prime 516 = 3701 := at_cut v516
  have q517 : Nat.nth Nat.Prime 517 = 3709 := at_cut v517
  have q1025 : Nat.nth Nat.Prime 1025 = 8171 := at_cut v1025
  have q1026 : Nat.nth Nat.Prime 1026 = 8179 := at_cut v1026
  have q2049 : Nat.nth Nat.Prime 2049 = 17891 := at_cut v2049
  have q2050 : Nat.nth Nat.Prime 2050 = 17903 := at_cut v2050
  have q4098 : Nat.nth Nat.Prime 4098 = 38917 := at_cut v4098
  have q4099 : Nat.nth Nat.Prime 4099 = 38921 := at_cut v4099
  have q8195 : Nat.nth Nat.Prime 8195 = 84061 := at_cut v8195
  have q8196 : Nat.nth Nat.Prime 8196 = 84067 := at_cut v8196
  interval_cases e
  · refine ⟨1, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3)) / 2 % 2
    rw [q2, q3, q4]
    decide
  · refine ⟨0, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 2 : ℤ) - Nat.nth Nat.Prime 1)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3)) / 2 % 2
    rw [q1, q2, q3, q4]
    decide
  · refine ⟨0, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 2 : ℤ) - Nat.nth Nat.Prime 1)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 6 : ℤ) - Nat.nth Nat.Prime 5)) / 2 % 2
    rw [q1, q2, q5, q6]
    decide
  · refine ⟨6, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 8 : ℤ) - Nat.nth Nat.Prime 7)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 16 : ℤ) - Nat.nth Nat.Prime 15)) / 2 % 2
    rw [q7, q8, q15, q16]
    decide
  · refine ⟨1, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 19 : ℤ) - Nat.nth Nat.Prime 18)) / 2 % 2
    rw [q2, q3, q18, q19]
    decide
  · refine ⟨2, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 36 : ℤ) - Nat.nth Nat.Prime 35)) / 2 % 2
    rw [q3, q4, q35, q36]
    decide
  · refine ⟨2, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 68 : ℤ) - Nat.nth Nat.Prime 67)) / 2 % 2
    rw [q3, q4, q67, q68]
    decide
  · refine ⟨1, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 131 : ℤ) - Nat.nth Nat.Prime 130)) / 2 % 2
    rw [q2, q3, q130, q131]
    decide
  · refine ⟨1, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 259 : ℤ) - Nat.nth Nat.Prime 258)) / 2 % 2
    rw [q2, q3, q258, q259]
    decide
  · refine ⟨3, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 5 : ℤ) - Nat.nth Nat.Prime 4)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 517 : ℤ) - Nat.nth Nat.Prime 516)) / 2 % 2
    rw [q4, q5, q516, q517]
    decide
  · refine ⟨0, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 2 : ℤ) - Nat.nth Nat.Prime 1)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 1026 : ℤ) - Nat.nth Nat.Prime 1025)) / 2 % 2
    rw [q1, q2, q1025, q1026]
    decide
  · refine ⟨0, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 2 : ℤ) - Nat.nth Nat.Prime 1)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 2050 : ℤ) - Nat.nth Nat.Prime 2049)) / 2 % 2
    rw [q1, q2, q2049, q2050]
    decide
  · refine ⟨1, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 4099 : ℤ) - Nat.nth Nat.Prime 4098)) / 2 % 2
    rw [q2, q3, q4098, q4099]
    decide
  · refine ⟨2, by norm_num; omega, ?_⟩
    change (Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3)) / 2 % 2 ≠
      (Int.natAbs ((Nat.nth Nat.Prime 8196 : ℤ) - Nat.nth Nat.Prime 8195)) / 2 % 2
    rw [q3, q4, q8195, q8196]
    decide

end GilH2

noncomputable section
namespace GilH2
open Finset Real Chebyshev
open scoped ArithmeticFunction

-- Two finite Abel estimates. The offset c need not vanish. Rising weights
-- cost a factor of two, and the falling weights then cost only their maximum.
def pref (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, a i

@[simp] lemma pref_zero (a : ℕ → ℝ) : pref a 0 = 0 := by simp [pref]

lemma step (a : ℕ → ℝ) (n : ℕ) : pref a (n+1) = pref a n + a (n+1) := by
  exact sum_Ioc_succ_top (Nat.zero_le n) _

lemma size_pref {a : ℕ → ℝ} (ha : ∀ i, 0 < i → |a i| ≤ 1) {n m : ℕ} (h : n ≤ m) :
    |pref a m - pref a n| ≤ (m:ℝ) - n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [step, add_sub_right_comm, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith [ha (m+1) (by omega)])

-- Increasing weights. Keep the boundary term inside the induction invariant.
lemma rising (a f : ℕ → ℝ) (c C : ℝ) (n : ℕ)
    (hc : ∀ j ≤ n, |pref a j - c| ≤ C) (hf : 0 ≤ f 0)
    (hm : ∀ j < n, f j ≤ f (j+1)) :
    |pref (fun i => a i * f i) n| ≤ 2 * C * f n := by
  have h : |pref (fun i => a i * f i) n - (pref a n - c) * f n| ≤ C * f n ∧
      0 ≤ f n := by
    induction n with
    | zero =>
      rw [pref_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hf]
      exact ⟨mul_le_mul_of_nonneg_right (hc 0 le_rfl) hf, hf⟩
    | succ n ih =>
      obtain ⟨ih, hn⟩ := ih (fun j hj => hc j (by omega)) (fun j hj => hm j (by omega))
      have hle := hm n (by omega)
      refine ⟨?_, hn.trans hle⟩
      rw [step, step a, show pref (fun i => a i * f i) n + a (n+1) * f (n+1) -
          (pref a n + a (n+1) - c) * f (n+1) =
          (pref (fun i => a i * f i) n - (pref a n - c) * f n) -
          (pref a n - c) * (f (n+1) - f n) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [ih, mul_le_mul_of_nonneg_right (hc n (by omega)) (sub_nonneg.mpr hle)]
  have h' := abs_sub_abs_le_abs_sub (pref (fun i => a i * f i) n) ((pref a n - c) * f n)
  rw [abs_mul, abs_of_nonneg h.2] at h'
  linarith only [h', h.1, mul_le_mul_of_nonneg_right (hc n le_rfl) h.2]

lemma falling (a b : ℕ → ℝ) (B M : ℝ) (n : ℕ)
    (ha : ∀ j ≤ n, |pref a j| ≤ M)
    (hb : ∀ j, 0 < j → j ≤ n → 0 ≤ b j ∧ b j ≤ B)
    (hm : ∀ j, 0 < j → j < n → b (j+1) ≤ b j)
    (hB : 0 ≤ B) : |pref (fun i => a i * b i) n| ≤ M * B := by
  let w := fun j => if j = 0 then B else b j
  have hw : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ B := by
    intro j hj
    unfold w
    split
    · exact ⟨hB, le_rfl⟩
    · exact hb j (by omega) hj
  have hd : ∀ j < n, w (j+1) ≤ w j := by
    intro j hj
    by_cases h : j = 0
    · rw [h, show w 0 = B by simp [w]]
      exact (hw 1 (by omega)).2
    · simpa [w,h] using hm j (by omega) hj
  have h : ∀ k ≤ n, |pref (fun i => a i * b i) k - pref a k * w k| ≤ M * (B - w k) := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ih =>
      intro hk
      have hle := hd k hk
      rw [step, step a, show pref (fun i => a i * b i) k + a (k+1) * b (k+1) -
          (pref a k + a (k+1)) * w (k+1) =
          (pref (fun i => a i * b i) k - pref a k * w k) +
          pref a k * (w k - w (k+1)) by rw [show w (k+1) = b (k+1) by simp [w]]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [ih (by omega), mul_le_mul_of_nonneg_right (ha k (by omega)) (sub_nonneg.mpr hle)]
  have h' := abs_sub_abs_le_abs_sub (pref (fun i => a i * b i) n) (pref a n * w n)
  rw [abs_mul, abs_of_nonneg (hw n le_rfl).1] at h'
  linarith only [h', h n le_rfl, mul_le_mul_of_nonneg_right (ha n le_rfl) (hw n le_rfl).1]

lemma abel (a f b : ℕ → ℝ) (c C B : ℝ) (n : ℕ)
    (hc : ∀ j ≤ n, |pref a j - c| ≤ C) (hf : 0 ≤ f 0)
    (hm : Monotone f) (hb : ∀ j, 0 < j → j ≤ n → 0 ≤ b j ∧ b j ≤ B)
    (hd : ∀ j, 0 < j → j < n → b (j+1) ≤ b j)
    (hB : 0 ≤ B) : |pref (fun i => a i * f i * b i) n| ≤ 2*C*f n*B := by
  apply falling (fun i => a i * f i) b B (2*C*f n) n _ hb hd hB
  intro j hj
  have hC := (abs_nonneg _).trans (hc 0 (Nat.zero_le _))
  exact (rising a f c C j (fun k hk => hc k (hk.trans hj)) hf
    (fun i _ => hm (Nat.le_succ i))).trans (mul_le_mul_of_nonneg_left (hm hj) (by positivity))

lemma abel_lower (a b : ℕ → ℝ) (K n : ℕ) (hn : K ≤ n)
    (ha : ∀ j, K ≤ j → 0 ≤ pref a j)
    (hb : 0 ≤ b n) (hm : ∀ j < n, b (j+1) ≤ b j)
    (he : ∀ j < K, b (j+1) = b j) :
    0 ≤ pref (fun i => a i * b i) n := by
  apply le_trans (mul_nonneg (ha n hn) hb)
  suffices ∀ j ≤ n, pref a j * b j ≤ pref (fun i => a i * b i) j from this n le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [step, step, add_mul]
    apply add_le_add (le_trans _ (ih (by omega))) le_rfl
    rcases lt_or_ge j K with h|h
    · rw [he j h]
    · exact mul_le_mul_of_nonneg_left (hm j hj) (ha j h)

-- Rearrange the divisor expansion of log by exchanging two finite sums.
lemma divisor_swap (N : ℕ) (g : ℕ → ℝ) :
    pref (fun n => g n * log n) N =
      ∑ d ∈ Ioc 0 N, Λ d * pref (fun k => g (d*k)) (N/d) := by
  unfold pref
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d * g n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn,hN⟩ := mem_Ioc.mp hn
      have he : (Ioc 0 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,hn.ne'⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, (Nat.le_of_dvd hn h.1).trans hN⟩,h.1⟩⟩
      rw [← sum_filter, he, ← sum_mul, ArithmeticFunction.vonMangoldt_sum, mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have hd' := (mem_Ioc.mp hd).1
      rw [← sum_filter, mul_sum]
      symm
      refine sum_bij (fun k _ => d*k) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        obtain ⟨hk,hm⟩ := mem_Ioc.mp hk
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd' hk,
          by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd').mp hm⟩,dvd_mul_right _ _⟩
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd' h
      · intro n hn
        obtain ⟨hn,⟨k,rfl⟩⟩ := mem_filter.mp hn
        obtain ⟨hp,hN⟩ := mem_Ioc.mp hn
        refine ⟨k,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hp, ?_⟩,rfl⟩
        rw [Nat.le_div_iff_mul_le hd', mul_comm]
        exact hN

def T (n : ℕ) : ℝ := pref (fun i => log i) n

lemma T_lam (N a : ℕ) : T (N/a) =
    ∑ d ∈ Ioc 0 N, Λ d * ↑(N/d/a) := by
  have h := divisor_swap (N/a) (fun _ => 1)
  simp only [one_mul, pref, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at h
  unfold T pref
  rw [h]
  have e : ∀ d, N/a/d = N/d/a := fun d => by rw [Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, mul_comm a d]
  simp_rw [e]
  apply sum_subset
  · intro d hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)⟩
  intro d hd h
  have hlt : N/a < d := lt_of_not_ge fun h' => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,h'⟩)
  rw [← e, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

-- Chebyshev's factorial combination. Its coefficient at a divisor d depends
-- only on the residue of ⌊N/d⌋ modulo 30 and is at most one.
lemma residue (k : ℕ) : (k:ℝ) - ↑(k/2) - ↑(k/3) - ↑(k/5) + ↑(k/30) ≤ 1 := by
  have check : ∀ j : Fin 30, (j.val : ℤ) - ↑(j.val/2) - ↑(j.val/3) -
      ↑(j.val/5) + ↑(j.val/30) ≤ 1 := by decide +kernel
  have h := check ⟨k%30,by omega⟩
  dsimp at h
  have hh : (k:ℤ) - ↑(k/2) - ↑(k/3) - ↑(k/5) + ↑(k/30) ≤ 1 := by omega
  have h' : (((k:ℤ) - ↑(k/2) - ↑(k/3) - ↑(k/5) + ↑(k/30) : ℤ):ℝ) ≤ ↑(1:ℤ) :=
    Int.cast_le.mpr hh
  push_cast at h'
  exact h'

lemma comb_le (N : ℕ) : T N - T (N/2) - T (N/3) - T (N/5) + T (N/30) ≤ psi N := by
  have h := T_lam N 1
  simp only [Nat.div_one] at h
  rw [h, T_lam, T_lam, T_lam, T_lam, psi, Nat.floor_natCast,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  simpa only [mul_sub, mul_add, mul_one] using
    mul_le_mul_of_nonneg_left (residue (N/d)) (ArithmeticFunction.vonMangoldt_nonneg (n := d))

-- Tangent bounds for x log x - x give both sides of the log-factorial
-- estimate without needing an integral or an asymptotic error term.
def prim (x : ℝ) := x * log x - x

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ prim y - prim x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have ht := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul (x/y), div_mul_cancel₀ _ hy.ne'] at ht
  unfold prim
  linarith

lemma T_bounds {n : ℕ} (hn : 1 ≤ n) :
    prim n + 1 ≤ T n ∧ T n ≤ prim n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [T, step, prim]
  | succ n hn ih =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hs : T (n+1) = T n + log ↑(n+1) := step _ _
    rw [hs, Nat.cast_succ]
    constructor
    · linarith [tangent (show 0 < (n:ℝ)+1 by positivity) hp]
    · linarith [tangent hp (show 0 < (n:ℝ)+1 by positivity)]

lemma T_err {N a : ℕ} (ha : 1 ≤ a) (han : a ≤ N) :
    |T (N/a) - prim ((N:ℝ)/a)| ≤ 1 + log N := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have h1 : 1 ≤ N/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa)
  have h2 : (1:ℝ) ≤ ↑(N/a) := by exact_mod_cast h1
  have hlo : (↑(N/a):ℝ) ≤ (N:ℝ)/a := by
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self N a
  have hhi : (N:ℝ)/a ≤ (↑(N/a):ℝ)+1 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (N/a)) |>.le
  have h3 : (N:ℝ)/a ≤ N := div_le_self (by positivity) (by exact_mod_cast ha)
  have h4 := h2.trans hlo
  have ht := T_bounds h1
  have h5 : 0 < (↑(N/a):ℝ) := by linarith
  have h6 : 0 < (N:ℝ)/a := by linarith
  rw [abs_le]
  constructor
  · linarith [tangent h6 h5, mul_nonneg (sub_nonneg.mpr hhi) (log_nonneg h4), log_le_log h6 h3]
  · linarith [tangent h5 h6, mul_nonneg (sub_nonneg.mpr hlo) (log_nonneg h2),
      log_le_log h5 (hlo.trans h3)]

lemma log4_bound : log 4 ≤ 1.387 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9]

lemma thetaU {x : ℝ} (hx : 0 ≤ x) : theta x ≤ 1.387*x :=
  (theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right log4_bound hx)

lemma psiU {x : ℝ} (hx : 0 ≤ x) : psi x ≤ 5.387*x :=
  (psi_le_const_mul_self hx).trans (mul_le_mul_of_nonneg_right (by linarith [log4_bound]) hx)

lemma comb_main {x : ℝ} (hx : 0 < x) :
    0.92129*x ≤ prim x - prim (x/2) - prim (x/3) - prim (x/5) + prim (x/30) := by
  have h : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  unfold prim
  rw [log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0), log_div hx.ne' (by norm_num : (3:ℝ) ≠ 0),
    log_div hx.ne' (by norm_num : (5:ℝ) ≠ 0), log_div hx.ne' (by norm_num : (30:ℝ) ≠ 0), h]
  have hl : 0.92129 ≤ (14*log 2 + 9*log 3 + 5*log 5)/30 := by
    linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right hl hx.le]

lemma log_cost {x : ℝ} (hx : 131072 ≤ x) : 5*(1 + log x) ≤ 0.0005*x := by
  have h : log 131072 ≤ 12 := by
    rw [show (131072:ℝ) = 2^17 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hl := log_le_sub_one_of_pos (show 0 < x / 131072 by linarith)
  rw [log_div (by linarith) (by norm_num)] at hl
  linarith

lemma psi_lower {n : ℕ} (hn : 131072 ≤ n) : 0.92079*n ≤ psi n := by
  have hx : (131072:ℝ) ≤ n := by exact_mod_cast hn
  have ht := T_bounds (show 1 ≤ n by omega)
  have h2 := (abs_le.mp (T_err (N:=n) (a:=2) (by decide) (by omega))).2
  have h3 := (abs_le.mp (T_err (N:=n) (a:=3) (by decide) (by omega))).2
  have h5 := (abs_le.mp (T_err (N:=n) (a:=5) (by decide) (by omega))).2
  have h30 := (abs_le.mp (T_err (N:=n) (a:=30) (by decide) (by omega))).1
  push_cast at h2 h3 h5 h30
  linarith only [h2,h3,h5,h30,ht.1,comb_le n,comb_main (show (0:ℝ) < n by linarith),
    log_cost hx, log_nonneg (show (1:ℝ) ≤ n by linarith)]

def cube (x : ℝ) : ℝ := x ^ (3:ℝ)⁻¹

lemma cube_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cube x := Real.rpow_nonneg hx _

lemma cube_pow {x : ℝ} (hx : 0 ≤ x) : cube x ^ 3 = x := by
  simpa [cube] using Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

lemma gap3 {x : ℝ} (_hx : 1 ≤ x) :
    psi x - theta x ≤ psi (√x) + psi (cube x) + psi (x ^ (5:ℝ)⁻¹) := by
  rw [sqrt_eq_rpow,show (1:ℝ)/2 = (2:ℝ)⁻¹ by norm_num]
  exact psi_sub_theta_le_psi_add_psi_add_psi x

lemma gap2 {x : ℝ} (hx : 1 ≤ x) :
    psi x - theta x ≤ 5.387*√x + 2*5.387*cube x := by
  have hx0 : 0 ≤ x := by linarith
  have h5 := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (5:ℝ)⁻¹ ≤ (3:ℝ)⁻¹)
  change _ ≤ cube x at h5
  linarith only [gap3 hx, psi_mono h5, psiU (cube_pos hx0), psiU (sqrt_nonneg x)]

lemma gap1 {x : ℝ} (hx : 1 ≤ x) : psi x - theta x ≤ 16.161 * √x := by
  have h : cube x ≤ √x := by
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  linarith [gap2 hx]

-- The cutoff 2^17 lets us use the same bound on the cube and fifth roots.
-- The resulting estimate will be applied only at integer arguments.
lemma theta_lower {n : ℕ} (hn : 131072 ≤ n) : 0.9*n ≤ theta n := by
  have hx : (131072:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 360 * √(n:ℝ) ≤ n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hc : 2500 * cube n ≤ n := by
    have hp := cube_pos (Nat.cast_nonneg (α := ℝ) n)
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow (by positivity),pow_succ (n:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [hs,hc,psi_lower hn,gap2 (show (1:ℝ) ≤ n by linarith),
    Nat.cast_nonneg (α := ℝ) n]

-- The unsigned mass left after extracting the first two prime powers.
lemma tail_mass {x : ℝ} (hx : 1 ≤ x) (hy : 983040 ≤ √x) :
    psi x - theta x - theta (√x) ≤ 0.038 * √x := by
  have hx0 : 0 ≤ x := by linarith
  have hc := cube_pos hx0
  have hc1 : 1 ≤ cube x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hc (by decide : (3:ℕ) ≠ 0)).mp
    rw [one_pow, cube_pow hx0]
    exact hx
  have h5 : x ^ (5:ℝ)⁻¹ ≤ √(√x) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hR : 99 * cube x ≤ √x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow hx0,pow_succ (√x) 2, Real.sq_sqrt hx0, mul_comm x]
    exact mul_le_mul_of_nonneg_right (by linarith) hx0
  have hs : 990 * √(√x) ≤ √x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hr : 9801 * √(cube x) ≤ √x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt hc]
    nlinarith
  linarith only [gap3 hx, gap1 (show 1 ≤ √x by linarith), gap1 hc1, thetaU hc,
    psi_mono h5, psiU (sqrt_nonneg (√x)), hs,hR,hr,hy]

-- Use the real character modulo four, including its value zero at even
-- integers. A period of the gap bits would preserve every adjacent sign
-- ratio and hence give one common sign for the shift.
def chi (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  unfold chi
  rw [Nat.mul_mod]
  have hm : m%4 < 4 := Nat.mod_lt _ (by decide)
  have hn : n%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases m%4 <;> interval_cases n%4 <;> norm_num

lemma chi_abs (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

lemma chi_two : chi 2 = 0 := by norm_num [chi]

lemma chi_odd {n : ℕ} (hn : Odd n) : chi n = 1 ∨ chi n = -1 := by
  obtain ⟨k,hk⟩ := hn
  unfold chi
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega

lemma chi_pref (n : ℕ) : |pref chi n - 1/2| ≤ 1/2 := by
  have h : pref chi n = if n%4 = 1 ∨ n%4 = 2 then 1 else 0 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [step,ih]
      unfold chi
      split_ifs <;> first | omega | norm_num
  rw [h]
  split <;> norm_num

abbrev p (i : ℕ) := Nat.nth Nat.Prime i
def sgn (i : ℕ) := chi (p i)

lemma pmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma pprime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

lemma sign_pm {i : ℕ} (h : 0 < i) : sgn i = 1 ∨ sgn i = -1 :=
  chi_odd (OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3.odd_nth_prime h)

lemma sign_step {i : ℕ} (h : 0 < i) :
    sgn (i+1) = sgn i * (if Gilbreath.d 1 i / 2 % 2 = 0 then 1 else -1) := by
  have hm : p i < p (i+1) := pmono (Nat.lt_succ_self i)
  have hg : Gilbreath.d 1 i = p (i+1) - p i := by
    change Int.natAbs ((p (i+1) : ℤ) - p i) = _
    omega
  rw [hg]
  have ho : Odd (p i) := OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3.odd_nth_prime h
  have ho' : Odd (p (i+1)) :=
    OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3.odd_nth_prime (by omega)
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := ho'
  unfold sgn chi
  split_ifs <;> first | omega | norm_num

lemma signed_shift {N P : ℕ} (h : ¬Diff N P) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, 0 < i → i+P ≤ N → sgn (i+P) = s * sgn i := by
  refine ⟨sgn (1+P) * sgn 1, ?_, ?_⟩
  · rcases sign_pm (i:=1+P) (by omega) with ha|ha <;>
      rcases sign_pm (i:=1) (by omega) with hb|hb <;> norm_num [ha,hb]
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    rcases sign_pm (i:=1) (by omega) with ha|ha <;> simp [ha]
  | succ i hi ih =>
    intro hN
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hg : Gilbreath.d 1 (j+1) / 2 % 2 = Gilbreath.d 1 (j+1+P) / 2 % 2 :=
      by_contra fun hn => h ⟨j, by omega, hn⟩
    rw [Nat.succ_add, sign_step (by omega), sign_step (show 0 < j+1 by omega),
      ih (by omega), hg, mul_assoc]

lemma integral_pref (P : ℕ) : ∃ z : ℤ, pref sgn P = z := by
  induction P with
  | zero => exact ⟨0,by simp⟩
  | succ P ih =>
    obtain ⟨z,h⟩ := ih
    rw [step,h]
    rcases sign_pm (i:=P+1) (by omega) with hs|hs
    · exact ⟨z+1,by simp [hs]⟩
    · exact ⟨z-1,by simp [hs,sub_eq_add_neg]⟩

lemma shifted_pref {N P : ℕ} {s : ℝ}
    (hs : ∀ i, 0 < i → i+P ≤ N → sgn (i+P) = s * sgn i)
    (n : ℕ) (hn : n+P ≤ N) :
    pref sgn (n+P) = pref sgn P + s * pref sgn n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, step, step sgn n, ih (by omega), show n+P+1 = n+1+P by omega,hs _ (by omega) hn]
    ring

lemma center_sub (μ : ℝ) (n : ℕ) :
    pref (fun i => sgn i - μ) n = pref sgn n - n*μ := by
  simp [pref,sum_sub_distrib]

lemma first_block {P n : ℕ} (hp : 0 < P) (h : n ≤ P) :
    |pref sgn n - n*(pref sgn P / P)| ≤ (P:ℝ)/2 ∧
    |pref sgn n - pref sgn P / 2| ≤ (P:ℝ)/2 := by
  have ha : ∀ i, 0 < i → |sgn i| ≤ 1 := fun i _ => chi_abs _
  have h₁ := size_pref ha (Nat.zero_le n)
  simp only [pref_zero,Nat.cast_zero,sub_zero] at h₁
  have h₂ := size_pref ha h
  have h₃ : (0:ℝ) < P := by exact_mod_cast hp
  have h₄ : (n:ℝ) ≤ P := by exact_mod_cast h
  constructor
  · apply (mul_le_mul_iff_right₀ h₃).mp
    have he : (P:ℝ) * |pref sgn n - n*(pref sgn P / P)| =
        |((P:ℝ)-n)*pref sgn n - n*(pref sgn P - pref sgn n)| := by
      have e : ((P:ℝ)-n)*pref sgn n - n*(pref sgn P - pref sgn n) =
          P * (pref sgn n - n*(pref sgn P / P)) := by field_simp; ring
      rw [e,abs_mul,abs_of_pos h₃]
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₄),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₄),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),sq_nonneg ((P:ℝ)-2*n)]
  · rw [abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith

-- In the periodic case subtract the mean of a full block. In the
-- antiperiodic case subtract half the first block sum from the prefixes.
-- The resulting absolute discrepancy repeats after a block in both cases.
lemma centered {N P : ℕ} (hp : 0 < P) (h : ¬Diff N P) :
    ∃ μ c : ℝ, (μ = 0 ∨ 1 ≤ |μ| * P) ∧
      ∀ n ≤ N, |pref (fun i => sgn i - μ) n - c| ≤ (P:ℝ)/2 := by
  obtain ⟨s,hpm,hs⟩ := signed_shift h
  have hp' : (0:ℝ) < P := by exact_mod_cast hp
  rcases hpm with rfl|rfl
  · refine ⟨pref sgn P / P,0,?_,?_⟩
    · obtain ⟨z,hz⟩ := integral_pref P
      by_cases h0 : z = 0
      · left; simp [hz,h0]
      · right
        rw [hz,abs_div,abs_of_pos hp',div_mul_cancel₀ _ hp'.ne']
        exact_mod_cast Int.one_le_abs h0
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases le_or_gt n P with h|h
      · rw [center_sub,sub_zero]
        exact (first_block hp h).1
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h.le
      rw [add_comm] at hr
      subst n
      have he := ih r (by omega) (by omega)
      rw [center_sub,sub_zero] at he
      rw [center_sub,sub_zero,shifted_pref hs _ hn, Nat.cast_add,one_mul,add_mul,
        mul_div_cancel₀ _ hp'.ne',add_comm (_ * _) (pref sgn P),add_sub_add_left_eq_sub]
      exact he
  · refine ⟨0,pref sgn P / 2,Or.inl rfl,?_⟩
    simp only [sub_zero]
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases le_or_gt n P with h|h
      · exact (first_block hp h).2
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h.le
      rw [add_comm] at hr
      subst n
      rw [shifted_pref hs _ hn, show pref sgn P + -1 * pref sgn r - pref sgn P / 2 =
        -(pref sgn r - pref sgn P / 2) by ring, abs_neg]
      exact ih r (by omega) (by omega)

lemma prime_sum (N : ℕ) (g : ℕ → ℝ) :
    (∑ q ∈ Nat.primesLE (p N), g q) = g 2 + pref (fun i => g (p i)) N := by
  have e : (∑ i ∈ Icc 0 N, g (p i)) = ∑ q ∈ Nat.primesLE (p N), g q := by
    refine sum_bij (fun i _ => p i) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun i hi => Nat.mem_primesLE.mpr ⟨pmono.monotone (mem_Icc.mp hi).2,pprime i⟩
    · exact fun _ _ _ _ h => pmono.injective h
    · intro q hq
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
      have he : p (Nat.count Nat.Prime q) = q := Nat.nth_count hp
      exact ⟨_,mem_Icc.mpr ⟨Nat.zero_le _, pmono.le_iff_le.mp (he.le.trans hle)⟩,he⟩
  rw [← e, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), show p 0 = 2 from Nat.nth_prime_zero_eq_two]
  rfl

lemma T_theta (N : ℕ) : T N ≤ theta (p N) := by
  rw [theta_eq_sum_primesLE_log, prime_sum]
  apply le_add_of_nonneg_of_le (log_nonneg (by norm_num))
  unfold T pref
  refine sum_le_sum fun i hi => log_le_log (by exact_mod_cast (mem_Ioc.mp hi).1) ?_
  exact_mod_cast (show i ≤ p i from le_trans (by omega : i ≤ i+2) (Nat.add_two_le_nth_prime i))

-- Bootstrap the *integer* logarithm twice at the given N.
lemma floor_scale {N e : ℕ} (hN : 9998 < N) (he : 14 ≤ e)
    (h : 2^e ≤ max 8192 (2 * (Nat.sqrt (N / Nat.log 2 N) / 5))) :
    2^(2*e+7) ≤ N ∧ 25*(2*e+7)*(2^e)^2 ≤ 4*N := by
  let d := Nat.log 2 N
  have hp : 16384 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have h13 : 13 ≤ d := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hs : 5*2^e ≤ 2*Nat.sqrt (N/d) := by dsimp [d]; omega
  have hsq : 25*(2^e)^2 ≤ 4*(N/d) := by
    have h1 := Nat.pow_le_pow_left hs 2
    rw [mul_pow,mul_pow] at h1
    exact h1.trans (Nat.mul_le_mul_left 4 (Nat.le_sqrt'.mp le_rfl))
  have hh : 25*d*(2^e)^2 ≤ 4*N := by
    calc
      _ = 25*(2^e)^2 * d := by ring
      _ ≤ 4*(N/d)*d := Nat.mul_le_mul_right d hsq
      _ ≤ 4*N := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have aux (k : ℕ) (hk : 4*2^k ≤ 25*d) : 2^(2*e+k) ≤ N := by
    rw [pow_add, mul_comm 2 e, pow_mul, mul_comm]
    have := (Nat.mul_le_mul_right ((2^e)^2) hk).trans hh
    rw [mul_assoc 4] at this
    omega
  have h6 := aux 6 (by norm_num; omega)
  have h6' : 2*e+6 ≤ d := Nat.le_log_of_pow_le (by decide) h6
  have h7 := aux 7 (by norm_num; omega)
  have h7' : 2*e+7 ≤ d := Nat.le_log_of_pow_le (by decide) h7
  exact ⟨h7,le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7')) hh⟩

-- The lower bound on the sum of log primes gives a lower bound on p N.
-- To estimate the logarithm at the actual prime, move from the comparison
-- point to √(p N) with the tangent inequality.
lemma calc_scale {t N X P : ℝ} (ht : 0 ≤ t) (hP : 0 < P)
    (hl : (35+2*t)*0.693 ≤ log N)
    (hN : 25*(35+2*t)*P^2 ≤ 4*N) (hX : N*(log N - 1) ≤ 1.387*X) :
    (60 + 3.5*t)*P ≤ √X := by
  apply Real.le_sqrt_of_sq_le
  have h : 1.387*(60+3.5*t)^2 ≤ (25/4)*(35+2*t)*((35+2*t)*0.693-1) := by
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg P)
  have h2 := mul_le_mul_of_nonneg_right hN (show 0 ≤ log N - 1 by linarith)
  have h3 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (35+2*t)*P^2 by positivity)
  linarith only [hX,h1,h2,h3]

lemma log_scale {t P Y : ℝ} (ht : 0 ≤ t) (hp : 16384 ≤ P)
    (hl : log P = (14+t)*log 2) (hy : (60 + 3.5*t)*P ≤ Y) :
    2*log Y * P ≤ 0.464*Y := by
  let z := (60+3.5*t)*P
  have hp' : 0 < P := by linarith
  have hz : 983040 ≤ z := by unfold z; nlinarith
  have hz' : 0 < z := by linarith
  have hlog : 1 ≤ log z := by
    have h := log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ z)
    rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_gt_d9]
  have h1 := log_le_sub_one_of_pos (show 0 < (60+3.5*t)/60 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h1
  have h2 := log_le_log (show (0:ℝ) < 60 by norm_num) (by norm_num : (60:ℝ) ≤ 2^6)
  rw [log_pow] at h2
  push_cast at h2
  have h3 : 2*log z ≤ 0.464*(60+3.5*t) := by
    unfold z
    rw [log_mul (by linarith) hp'.ne', hl]
    nlinarith only [h1,h2,ht,log_two_lt_d9]
  have h4 : 2*log z * P ≤ 0.464*z := by
    unfold z at *
    linarith only [mul_le_mul_of_nonneg_right h3 hp'.le]
  have hY : 0 < Y := hz'.trans_le hy
  have h5 := log_le_sub_one_of_pos (div_pos hY hz')
  rw [log_div hY.ne' hz'.ne'] at h5
  have h6 := mul_le_mul_of_nonneg_right h5 hz'.le
  rw [sub_mul (Y/z),div_mul_cancel₀ _ hz'.ne'] at h6
  have h7 : log Y * z ≤ log z * Y := by
    change z ≤ Y at hy
    nlinarith only [hy,hlog,h6]
  apply (mul_le_mul_iff_left₀ hz').mp
  linarith only [mul_le_mul_of_nonneg_right h7 hp'.le,mul_le_mul_of_nonneg_left h4 hY.le]

lemma scale {N e : ℕ} (hN : 9998 < N) (he : 14 ≤ e)
    (h : 2^e ≤ max 8192 (2 * (Nat.sqrt (N / Nat.log 2 N) / 5))) :
    983040 ≤ √(p N:ℝ) ∧ 60*(↑(2^e : ℕ):ℝ) ≤ √(p N:ℝ) ∧
    log (p N) ≤ 0.00003*√(p N:ℝ) ∧ ↑(2^e : ℕ)/2 * log (p N) ≤ 0.232*√(p N:ℝ) := by
  obtain ⟨hpow,hh⟩ := floor_scale hN he h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
  have hh' : (25:ℝ)*(35+2*t)*(↑(2^(14+t) : ℕ):ℝ)^2 ≤ 4*N := by
    rw [show 2*(14+t)+7 = 35+2*t by omega] at hh
    exact_mod_cast hh
  have hpow' : (2:ℝ)^(2*(14+t)+7) ≤ N := by exact_mod_cast hpow
  have hl := log_le_log (by positivity) hpow'
  rw [log_pow] at hl
  push_cast at hl
  have hl' : (35+2*(t:ℝ))*0.693 ≤ log N := by
    nlinarith only [hl,log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) t]
  have hp : (16384:ℝ) ≤ ↑(2^(14+t) : ℕ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 ≤ 14+t))
  have hx : (N:ℝ)*(log N - 1) ≤ 1.387*p N := by
    have hT := (T_bounds (show 1 ≤ N by omega)).1
    unfold prim at hT
    linarith only [hT,T_theta N,thetaU (Nat.cast_nonneg (α:=ℝ) (p N))]
  have hy := calc_scale (Nat.cast_nonneg t) (by linarith : (0:ℝ) < ↑(2^(14+t) : ℕ)) hl' hh' hx
  have hy' : 60*(↑(2^(14+t) : ℕ):ℝ) ≤ √(p N:ℝ) := by
    linarith only [hy, mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (Nat.cast_nonneg (2^(14+t)))]
  have hxy : 983040 ≤ √(p N:ℝ) := by linarith
  have hL := log_scale (Nat.cast_nonneg t) hp (by push_cast; rw [log_pow]; push_cast; rfl) hy
  have heq := log_pow (√(p N:ℝ)) 2
  rw [Real.sq_sqrt (by positivity), Nat.cast_ofNat] at heq
  rw [← heq] at hL
  have l0 : 0 ≤ log (p N) := log_nonneg (by exact_mod_cast (pprime N).one_le)
  refine ⟨hxy,hy',?_,?_⟩
  · nlinarith only [l0,hp,hL,hxy]
  · linarith only [hL]

-- Sum successive odd terms in closed form. A common endpoint adds a zero cube.
def phi (z u : ℝ) := (z^3 - 3*z*u^2)/2
def piece (n : ℕ) (u : ℝ) := phi 1 u - (-1:ℝ)^n * phi (1-2*n*u) u
def band (n : ℕ) (u : ℝ) : Prop := |1-2*n*u| ≤ u

lemma piece_next (n : ℕ) (u : ℝ) :
    piece (n+1) u = piece n u + (-1:ℝ)^n * (1-(2*n+1)*u)^3 := by
  unfold piece phi
  rw [pow_succ,Nat.cast_succ]
  ring

lemma chi_even (n : ℕ) : chi (2*n) = 0 := by rw [chi_mul,chi_two,zero_mul]

lemma chi_succ (n : ℕ) : chi (2*n+1) = (-1:ℝ)^n := by
  induction n with
  | zero => norm_num [chi]
  | succ n ih =>
    rw [pow_succ,← ih]
    unfold chi
    split_ifs <;> first | omega | norm_num

lemma kernel_aux (u : ℝ) (n : ℕ) :
    pref (fun k => chi k * (1 - k*u)^3) (2*n) = piece n u := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    have h : chi (2*n+1+1) = 0 := by rw [show 2*n+1+1 = 2*(n+1) by omega, chi_even]
    rw [show 2*(n+1) = 2*n+1+1 by omega,step,step,ih,h,zero_mul,add_zero,chi_succ,piece_next]
    push_cast
    rfl

lemma kernel_eval (u : ℝ) (k : ℕ) :
    pref (fun j => chi j * (1 - j*u)^3) k = piece ((k+1)/2) u := by
  have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  rcases h with h|h
  · rw [show (k+1)/2 = k/2 by omega]
    conv => lhs; arg 2; rw [h]
    exact kernel_aux u (k/2)
  · have he := kernel_aux u ((k+1)/2)
    rw [show 2*((k+1)/2) = k+1 by omega,step,
      show chi (k+1) = 0 by rw [show k+1 = 2*((k+1)/2) by omega,chi_even],zero_mul,add_zero] at he
    exact he

lemma phi_abs {z u : ℝ} (h : |z| ≤ u) : |phi z u| ≤ u^3 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  unfold phi
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg (sq_nonneg (z-u)) (by linarith : 0 ≤ 2*u+z)]
  · linarith only [mul_nonneg (sq_nonneg (z+u)) (by linarith : 0 ≤ 2*u-z)]

lemma band_small {n : ℕ} {u : ℝ} (hn : 2 ≤ n) (hu : band n u) : u ≤ 1/3 := by
  have h0 : 0 ≤ u := (abs_nonneg _).trans hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold band at hu
  nlinarith [(abs_le.mp hu).1]

lemma piece_one (u : ℝ) : piece 1 u = (1-u)^3 := by norm_num [piece,phi]; ring

lemma piece_bounds {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : band n u) (hu1 : u ≤ 1) :
    (0 ≤ piece n u ∧ piece n u ≤ 1/2) ∧ 1/2 - 2*u^2 ≤ piece n u := by
  have h0 : 0 ≤ u := (abs_nonneg _).trans hu
  have hb := phi_abs hu
  have he : |piece n u - phi 1 u| ≤ u^3 := by
    simp only [piece,sub_sub_cancel_left,abs_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hb
  rw [abs_le] at he
  unfold phi at he
  have hu2 := mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)
  have ha : 0 ≤ piece n u := by
    rcases eq_or_lt_of_le hn with h|h
    · subst n
      rw [piece_one]
      exact pow_nonneg (by linarith) _
    · have h3 := band_small h hu
      nlinarith
  refine ⟨⟨ha,by nlinarith⟩,?_⟩
  rcases le_total u (1/2) with h|h
  · linarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]
  · nlinarith

-- Minus one third of the derivative on a piece.
def slope (n : ℕ) (u : ℝ) : ℝ :=
  let z := 1-2*n*u
  u + (-1:ℝ)^n * (n*(u^2-z^2)-u*z)

lemma slope_pos {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : band n u) : 0 ≤ slope n u := by
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    norm_num [slope]
    nlinarith [sq_nonneg (1-u)]
  have h3 := band_small h hu
  let z := 1-2*(n:ℝ)*u
  have hz : |z| ≤ u := hu
  have hu0 := (abs_nonneg _).trans hz
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  have hnu : n*u ≤ 2/3 := by unfold z at hl; linarith
  have hz2 : 0 ≤ u^2-z^2 := by nlinarith
  have he : |(-1:ℝ)^n * (n*(u^2-z^2)-u*z)| ≤ u := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(u^2-z^2)), abs_mul, abs_of_nonneg hu0]
    linarith only [mul_le_mul_of_nonneg_left hz hu0,
      mul_le_mul_of_nonneg_right hnu hu0, mul_le_mul_of_nonneg_right h3 hu0,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg z)]
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp he).1

-- Simpson's identity here is just a polynomial identity of degree three.
lemma piece_mono {n : ℕ} {u v : ℝ} (hn : 1 ≤ n) (hu : band n u)
    (hv : band n v) (hle : u ≤ v) : piece n v ≤ piece n u := by
  have hm : band n ((u+v)/2) := by
    unfold band at *
    rw [abs_le] at *
    constructor <;> linarith
  have e : piece n u - piece n v =
      (v-u)/2 * (slope n u + 4*slope n ((u+v)/2) + slope n v) := by
    unfold piece phi slope
    ring
  rw [← sub_nonneg,e]
  exact mul_nonneg (by linarith) (by linarith [slope_pos hn hu,slope_pos hn hm,slope_pos hn hv])

lemma pieces_mono {m n : ℕ} {u v : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hu : band n u) (hv : band m v) (hle : u ≤ v) : piece m v ≤ piece n u := by
  induction n,hmn using Nat.le_induction generalizing u with
  | base => exact piece_mono hm hu hv hle
  | succ n hn ih =>
    let w := 1/(2*(n:ℝ)+1)
    have hw : (2*(n:ℝ)+1)*w = 1 := mul_div_cancel₀ _ (by positivity)
    have hw0 : 0 ≤ w := by unfold w; positivity
    have h1 : band n w := by unfold band; rw [abs_le]; constructor <;> linarith
    have h2 : band (n+1) w := by
      unfold band
      rw [abs_le,Nat.cast_succ]
      constructor <;> linarith
    have huw : u ≤ w := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp
      unfold band at hu
      rw [abs_le,Nat.cast_succ] at hu
      linarith
    have hwv : w ≤ v := by
      apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(n:ℝ)+1)).mp
      have hv0 := (abs_nonneg _).trans hv
      have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hn
      unfold band at hv
      linarith [(abs_le.mp hv).2,mul_le_mul_of_nonneg_right hmn' hv0]
    have he : piece (n+1) w = piece n w := by rw [piece_next,hw]; norm_num
    exact (ih h1 hwv).trans (he ▸ piece_mono (by omega) hu h2 huw)

def W (X d : ℕ) : ℝ := pref (fun k => chi k * (1 - k*((d:ℝ)/X))^3) (X/d)

lemma kernel_band {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) :
    1 ≤ (X/d+1)/2 ∧ band ((X/d+1)/2) ((d:ℝ)/X) := by
  have hX : (0:ℝ) < X := by exact_mod_cast hd.trans_le hdX
  have hk : 1 ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  refine ⟨by omega,?_⟩
  let n := (X/d+1)/2
  have h₁ : 2*n*d ≤ X + d := by
    have h := Nat.mul_le_mul_right d (show 2*n ≤ X/d+1 by unfold n; omega)
    rw [add_mul,one_mul] at h
    exact h.trans (Nat.add_le_add_right (Nat.div_mul_le_self X d) _)
  have h₂ : X ≤ (2*n+1)*d :=
    (Nat.lt_mul_div_succ X hd).le.trans (by
      rw [mul_comm d]
      exact Nat.mul_le_mul_right d (by unfold n; omega))
  have h₁' : 2*(n:ℝ)*d ≤ X + (d:ℝ) := by exact_mod_cast h₁
  have h₂' : (X:ℝ) ≤ (2*(n:ℝ)+1)*d := by exact_mod_cast h₂
  change |1-2*(n:ℝ)*(d/X)| ≤ (d:ℝ)/X
  rw [abs_le]
  constructor <;> field_simp <;> linarith

lemma W_bounds {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) :
    (0 ≤ W X d ∧ W X d ≤ 1/2) ∧ 1/2 - 2*((d:ℝ)/X)^2 ≤ W X d := by
  obtain ⟨hn,hb⟩ := kernel_band hd hdX
  unfold W
  rw [kernel_eval]
  exact piece_bounds hn hb ((div_le_one (by exact_mod_cast hd.trans_le hdX : (0:ℝ) < X)).mpr
    (by exact_mod_cast hdX))

lemma W_mono {X d e : ℕ} (hd : 0 < d) (he : d ≤ e) (hX : e ≤ X) :
    W X e ≤ W X d := by
  obtain ⟨hm,hv⟩ := kernel_band (hd.trans_le he) hX
  obtain ⟨_,hu⟩ := kernel_band hd (he.trans hX)
  unfold W
  rw [kernel_eval,kernel_eval]
  have h : X/e ≤ X/d := Nat.div_le_div_left he hd
  exact pieces_mono hm (by omega) hu hv
    (div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity))

lemma log_mono_nat : Monotone (fun i : ℕ => log i) := by
  intro i j hij
  rcases eq_or_ne i 0 with h|h
  · subst i
    rcases eq_or_ne j 0 with h|h
    · subst j; exact le_rfl
    · simp only [Nat.cast_zero,log_zero]
      exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  exact log_le_log (by positivity) (by exact_mod_cast hij)

def sw (X d : ℕ) : ℝ := chi d * Λ d * W X d

-- The original smoothed sum is bounded by log X using the ordinary
-- character prefixes. The divisor expansion brings in the same W on
-- the primes, prime squares and remaining prime powers.
lemma smooth (X : ℕ) (hX : 0 < X) :
    |∑ d ∈ Ioc 0 X, sw X d| ≤ log X := by
  let b := fun i : ℕ => (1-(i:ℝ)/X)^3
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hd : ∀ i : ℕ, i ≤ X → 0 ≤ 1-(i:ℝ)/X := by
    intro i hi
    exact sub_nonneg.mpr ((div_le_one hx).mpr (by exact_mod_cast hi))
  have hb : ∀ j, 0 < j → j ≤ X → 0 ≤ b j ∧ b j ≤ 1 := by
    intro j _ hj
    exact ⟨pow_nonneg (hd j hj) _,pow_le_one₀ (hd j hj) (sub_le_self _ (by positivity))⟩
  have hm : ∀ j, 0 < j → j < X → b (j+1) ≤ b j := by
    intro j _ hj
    exact pow_le_pow_left₀ (hd _ hj) (sub_le_sub_left
      (div_le_div_of_nonneg_right (by push_cast; linarith) hx.le) _) _
  have ha := abel chi (fun i => log i) b (1/2) (1/2) 1 X
    (fun i _ => chi_pref i) (by simp) log_mono_nat hb hm (by norm_num)
  have he : pref (fun i => chi i * log i * b i) X = ∑ d ∈ Ioc 0 X, sw X d := by
    calc
      _ = pref (fun i => chi i * b i * log i) X := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [divisor_swap X (fun i => chi i * b i)]
        refine sum_congr rfl fun d _ => ?_
        unfold sw W pref
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun k _ => ?_
        unfold b
        rw [chi_mul,Nat.cast_mul]
        ring
  rw [← he]
  linarith only [ha]

def mass (m : ℕ) (w : ℕ → ℝ) := ∑ q ∈ Nat.primesLE m, log q * w q
def B (X : ℕ) := mass X (W X) - log 2 * W X 2
def Q (X : ℕ) := mass ⌊√(X:ℝ)⌋₊ (fun q => W X (q^2)) - log 2 * W X 4

lemma prime_err {N P : ℕ} {μ c : ℝ}
    (hc : ∀ n ≤ N, |pref (fun i => sgn i - μ) n - c| ≤ (P:ℝ)/2) :
    |(∑ q ∈ Nat.primesLE (p N), sw (p N) q) - μ*B (p N)| ≤ (P:ℝ)/2*log (p N) := by
  have hb : ∀ i, 0 < i → i ≤ N → 0 ≤ W (p N) (p i) ∧ W (p N) (p i) ≤ 1/2 :=
    fun i _ hi => (W_bounds (pprime i).pos (pmono.monotone hi)).1
  have hd : ∀ i, 0 < i → i < N → W (p N) (p (i+1)) ≤ W (p N) (p i) :=
    fun i _ hi => W_mono (pprime i).pos (pmono.monotone (Nat.le_succ i)) (pmono.monotone hi)
  have h := abel (fun i => sgn i - μ) (fun i => log (p i)) (fun i => W (p N) (p i))
    c (P/2) (1/2) N hc (log_nonneg (by exact_mod_cast (pprime 0).one_le))
    (log_mono_nat.comp pmono.monotone) hb hd (by norm_num)
  have he : (∑ q ∈ Nat.primesLE (p N), sw (p N) q) - μ*B (p N) =
      pref (fun i => (sgn i - μ) * log (p i) * W (p N) (p i)) N := by
    unfold B mass
    rw [prime_sum,prime_sum]
    have h2 : sw (p N) 2 = 0 := by simp [sw,chi_two]
    rw [h2,zero_add,Nat.cast_ofNat,add_sub_cancel_left]
    unfold pref
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold sw sgn
    rw [ArithmeticFunction.vonMangoldt_apply_prime (pprime i)]
    ring
  rw [he]
  linarith only [h]

lemma sq_le {X q : ℕ} (h : q ≤ ⌊√(X:ℝ)⌋₊) : q^2 ≤ X := by
  have h' := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp h
  exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp h'

def squares (X : ℕ) := (Nat.primesLE ⌊√(X:ℝ)⌋₊).image fun q => q^2
def remSet (X : ℕ) := Ioc 0 X \ (Nat.primesLE X ∪ squares X)

lemma split_sum (X : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 X, f d) = (∑ d ∈ remSet X, f d) + (∑ q ∈ Nat.primesLE X, f q) +
      ∑ q ∈ Nat.primesLE ⌊√(X:ℝ)⌋₊, f (q^2) := by
  have hsub : Nat.primesLE X ∪ squares X ⊆ Ioc 0 X := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
      exact mem_Ioc.mpr ⟨hp.pos,hle⟩
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
      exact mem_Ioc.mpr ⟨pow_pos hp.pos _,sq_le hle⟩
  have hdis : Disjoint (Nat.primesLE X) (squares X) := by
    apply disjoint_left.mpr
    intro d hd hs
    obtain ⟨q,_,rfl⟩ := mem_image.mp hs
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (Nat.mem_primesLE.mp hd).2
  rw [← sum_sdiff hsub, sum_union hdis, ← add_assoc]
  unfold remSet squares
  rw [sum_image (by
    intro i _ j _ h
    change i^2 = j^2 at h
    exact (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)) h)]

lemma mass_rem (X : ℕ) :
    (∑ d ∈ remSet X, Λ d) = psi X - theta X - theta (√(X:ℝ)) := by
  rw [psi,Nat.floor_natCast, split_sum X (fun d => Λ d), theta_eq_sum_primesLE_log,
    theta_eq_sum_primesLE]
  have he (m : ℕ) : (∑ q ∈ Nat.primesLE m, Λ q) = ∑ q ∈ Nat.primesLE m, log q :=
    sum_congr rfl fun _ h => ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp h).2
  simp_rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0)]
  rw [he, he]
  ring

lemma signed_square {X : ℕ} (hx : 4 ≤ X) :
    (∑ q ∈ Nat.primesLE ⌊√(X:ℝ)⌋₊, sw X (q^2)) = Q X := by
  let m := ⌊√(X:ℝ)⌋₊
  have h2 : 2 ∈ Nat.primesLE m := Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2^2 ≤ X from hx))),Nat.prime_two⟩
  unfold Q mass
  rw [eq_sub_iff_add_eq]
  have h2' : (∑ q ∈ Nat.primesLE m, if q = 2 then log 2 * W X 4 else 0) = log 2 * W X 4 :=
    by simp [h2]
  rw [← h2', ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hp := (Nat.mem_primesLE.mp hq).2
  unfold sw
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, sq, chi_mul]
  rcases hp.eq_two_or_odd with h|h
  · subst q; norm_num [chi_two]
  have hn : q ≠ 2 := by rintro rfl; norm_num at h
  rcases chi_odd (hp.odd_of_ne_two hn) with he|he <;> simp [he,hn,sq]

lemma rem_bound {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hy : 983040 ≤ √(X:ℝ)) :
    |∑ d ∈ remSet X, sw X d| ≤ 0.019 * √(X:ℝ) := by
  calc
    _ ≤ ∑ d ∈ remSet X, |sw X d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ remSet X, Λ d * (1/2) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hX⟩ := mem_Ioc.mp (mem_sdiff.mp hd).1
      have hw := (W_bounds hd hX).1
      unfold sw
      rw [abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 := mul_le_mul_of_nonneg_right (chi_abs d)
        (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
      rw [one_mul] at h1
      exact mul_le_mul h1 hw.2 hw.1 ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by rw [← sum_mul, mass_rem]; linarith only [tail_mass hx hy]

lemma mass_mono {m n : ℕ} {v w : ℕ → ℝ} (hm : m ≤ n)
    (hw : ∀ q, 0 < q → q ≤ n → 0 ≤ w q)
    (hv : ∀ q, 0 < q → q ≤ m → v q ≤ w q) :
    mass m v ≤ mass n w := by
  have sub : Nat.primesLE m ⊆ Nat.primesLE n := by
    intro q h
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hle.trans hm,hp⟩
  unfold mass
  apply (sum_le_sum (s := Nat.primesLE m) (g := fun q : ℕ => log q * w q) _).trans
  · exact sum_le_sum_of_subset_of_nonneg sub fun q hq _ =>
      let h := Nat.mem_primesLE.mp hq
      mul_nonneg (log_nonneg (by exact_mod_cast h.2.one_le)) (hw q h.2.pos h.1)
  · intro q hq
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
    exact mul_le_mul_of_nonneg_left (hv q hp.pos hle) (log_nonneg (by exact_mod_cast hp.one_le))

lemma mass_const (m : ℕ) (c : ℝ) :
    mass m (fun _ => c) = theta m * c := by
  rw [theta_eq_sum_primesLE_log, mass, sum_mul]

lemma two_cost {X d : ℕ} (hd : 0 < d) (hX : d ≤ X) :
    0 ≤ log 2 * W X d ∧ log 2 * W X d ≤ 1 := by
  have h := (W_bounds hd hX).1
  have h0 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  exact ⟨mul_nonneg h0 h.1, by linarith [mul_le_mul_of_nonneg_left h.2 h0,log_two_lt_d9]⟩

lemma B_lower {X : ℕ} (hX : 1000000 ≤ X) : 0.08*X ≤ B X := by
  have hm : 131072 ≤ X/4 := by omega
  have hh : mass (X/4) (fun _ => 3/8) ≤ mass X (W X) := by
    apply mass_mono (Nat.div_le_self _ _) (fun _ h h' => (W_bounds h h').1.1)
    intro q hq h
    have h1 : (q:ℝ)/X ≤ 1/4 := by
      rw [div_le_div_iff₀ (by positivity : (0:ℝ) < X) (by norm_num), one_mul]
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp h
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2,(W_bounds hq (h.trans (Nat.div_le_self _ _))).2]
  have h4 : (X:ℝ) ≤ 4*↑(X/4)+3 := by exact_mod_cast (show X ≤ 4*(X/4)+3 by omega)
  rw [mass_const] at hh
  unfold B
  linarith only [h4,hh,theta_lower hm,(two_cost (by decide : 0 < 2) (by omega : 2 ≤ X)).2,
    show (1000000:ℝ) ≤ X by exact_mod_cast hX]

lemma Q_upper {X : ℕ} (hX : 4 ≤ X) : Q X ≤ 0.694*√(X:ℝ) := by
  let m := ⌊√(X:ℝ)⌋₊
  have h : mass m (fun q => W X (q^2)) ≤ mass m (fun _ => 1/2) :=
    mass_mono le_rfl (fun _ _ _ => by norm_num)
      (fun q hq hm => (W_bounds (pow_pos hq _) (sq_le hm)).1.2)
  rw [mass_const] at h
  unfold Q
  have h' : (m:ℝ) ≤ √(X:ℝ) := Nat.floor_le (by positivity)
  linarith only [h,thetaU (Nat.cast_nonneg (α:=ℝ) m),h',
    (two_cost (by decide : 0 < 4) hX).1, Real.sqrt_nonneg (X:ℝ)]

-- For squares use a decreasing lower weight, flattened through 2^17.
-- Thus a weight drop only needs a nonnegative prefix beyond the cutoff.
-- A telescoping fifth power pays for the fourth moment of the weight.
def wt (y : ℝ) (k : ℕ) : ℝ := 1/2 - 2*(max (k:ℝ) 131072)^4/y^4

lemma wt_down {y : ℝ} (i : ℕ) : wt y (i+1) ≤ wt y i := by
  unfold wt
  gcongr
  exact Nat.le_succ _

lemma wt_const {y : ℝ} {i : ℕ} (hi : i < 131072) : wt y (i+1) = wt y i := by
  have h : (↑(i+1):ℝ) ≤ 131072 := by exact_mod_cast hi
  have h' : (i:ℝ) ≤ 131072 := by exact_mod_cast hi.le
  unfold wt
  rw [max_eq_right h,max_eq_right h']

lemma wt_pos {y : ℝ} (hy : 983040 ≤ y) {j : ℕ} (hj : (j:ℝ) ≤ 0.7*y) :
    0 ≤ wt y j := by
  have h0 : 0 < y := by linarith
  have hb : max (j:ℝ) 131072 ≤ 0.7*y := max_le hj (by linarith)
  unfold wt
  rw [sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hb 4, pow_nonneg h0.le 4]

lemma wt_le {X q : ℕ} (hq : 0 < q) (h : q ≤ ⌊√(X:ℝ)⌋₊) :
    wt (√(X:ℝ)) q ≤ W X (q^2) := by
  apply le_trans _ (W_bounds (pow_pos hq _) (sq_le h)).2
  unfold wt
  rw [show (√(X:ℝ))^4 = (X:ℝ)^2 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]]
  rw [Nat.cast_pow,div_pow,← pow_mul, ← mul_div_assoc]
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 4)
      (by norm_num)) (by positivity)

def dev (i : ℕ) : ℝ := (if i.Prime then log i else 0) - 0.9

lemma dev_pos (i : ℕ) (h : 131072 ≤ i) : 0 ≤ pref dev i := by
  have hh := theta_lower h
  rw [theta, Nat.floor_natCast, sum_filter] at hh
  unfold dev pref
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  linarith

lemma wt_mass {y : ℝ} (hy : 983040 ≤ y) {j : ℕ} (hj : (j:ℝ) ≤ 0.7*y)
    (hl : 131072 ≤ j) : 0.9 * pref (wt y) j ≤ mass j (wt y) := by
  have h := abel_lower dev (wt y) 131072 j hl dev_pos (wt_pos hy hj)
    (fun i _ => wt_down i) (fun _ => wt_const)
  have he : Nat.primesLE j = (Ioc 0 j).filter Nat.Prime := by
    ext i
    simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  unfold mass pref
  rw [he,sum_filter,mul_sum]
  unfold pref dev at h
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib] at h
  exact sub_nonneg.mp h

lemma wt_sum {y : ℝ} (hy : 983040 ≤ y) (j : ℕ) :
    0.4993*j - 0.4*((j:ℝ)+1)^5/y^4 ≤ pref (wt y) j := by
  have hy0 : 0 < y := by linarith
  have hy4 : 2*(131072:ℝ)^4 ≤ 0.0007*y^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hy 4]
  induction j with
  | zero =>
    rw [pref_zero, Nat.cast_zero, mul_zero, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  | succ j ih =>
    rw [step,Nat.cast_succ]
    apply le_trans _ (add_le_add ih (le_refl (wt y (j+1))))
    unfold wt
    rw [Nat.cast_succ]
    have hm : (max ((j:ℝ)+1) 131072)^4 ≤ ((j:ℝ)+1)^4 + 131072^4 := by
      rcases le_total ((j:ℝ)+1) 131072 with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    have ht : 5*((j:ℝ)+1)^4 ≤ ((j:ℝ)+1+1)^5 - ((j:ℝ)+1)^5 := by
      have hj : 0 ≤ (j:ℝ)+1 := by positivity
      linarith only [hj,pow_nonneg hj 2,pow_nonneg hj 3]
    field_simp
    linarith only [hm,ht,hy4]

lemma Q_lower {X : ℕ} (hx : 4 ≤ X) (hy : 983040 ≤ √(X:ℝ)) :
    0.253*√(X:ℝ) ≤ Q X := by
  let y := √(X:ℝ)
  let j := ⌊0.7*y⌋₊
  change 983040 ≤ y at hy
  have hp : 0 < y := by linarith
  have hj : (j:ℝ) ≤ 0.7*y := Nat.floor_le (by positivity)
  have hj' : 0.7*y < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hK : 131072 ≤ j := by exact_mod_cast (show (131072:ℝ) ≤ j by linarith)
  have hjm : j ≤ ⌊y⌋₊ := Nat.le_floor (by linarith)
  have hm : mass j (wt y) ≤ mass ⌊y⌋₊ (fun q => W X (q^2)) := by
    apply mass_mono hjm
    · exact fun q hq h => (W_bounds (pow_pos hq _) (sq_le h)).1.1
    · exact fun q hq h => wt_le hq (h.trans hjm)
  have h5 : 0.4*((j:ℝ)+1)^5/y^4 ≤ 0.4*0.7001^5*y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity)
      (show (j:ℝ)+1 ≤ 0.7001*y by linarith) 5]
  have h2 := (two_cost (by decide : 0 < 4) hx).2
  change 0.253*y ≤ mass ⌊y⌋₊ (fun q => W X (q^2)) - log 2 * W X 4
  linarith only [hm,wt_mass hy hj hK,wt_sum hy j,h2,h5,hj',hy]

-- The square term forces a positive contribution of at least 0.253 Y.
-- If the mean is nonzero, its magnitude is at least 1/P, and the unsigned
-- prime mass is already large enough to preclude cancellation.
lemma incompatible {Y P m b q : ℝ} (hy : 983040 ≤ Y) (hp : 0 < P)
    (hpy : 60*P ≤ Y) (hmu : m = 0 ∨ 1 ≤ |m| * P)
    (hb : 0.08*Y^2 ≤ b) (hl : 0.253*Y ≤ q) (hu : q ≤ 0.694*Y)
    (herr : |m*b + q| ≤ 0.25103*Y) : False := by
  rw [abs_le] at herr
  rcases hmu with rfl|hmu
  · linarith
  have hY : 0 < Y := by linarith
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hq0 : 0 ≤ q := by linarith
  have hm : |m| * b ≤ 0.94503*Y := by
    rw [← abs_of_nonneg hb0, ← abs_mul,abs_le]
    constructor <;> linarith
  have hh := mul_le_mul_of_nonneg_right hmu hb0
  have h' := mul_le_mul_of_nonneg_right hm hp.le
  linarith only [hh,h',hb,mul_le_mul_of_nonneg_right hpy hY.le,sq_pos_of_pos hY]

lemma large {N e : ℕ} (hN : 9998 < N) (he : 14 ≤ e)
    (h : 2^e ≤ max 8192 (2 * (Nat.sqrt (N / Nat.log 2 N) / 5))) :
    Diff N (2^e) := by
  by_contra hn
  obtain ⟨hy,hpy,hL,hPL⟩ := scale hN he h
  have hp : 0 < (2:ℕ)^e := by positivity
  obtain ⟨μ,c,hmu,hc⟩ := centered hp hn
  set X := p N
  have hX : 1000000 ≤ X := by
    have hy2 := pow_le_pow_left₀ (by norm_num) hy 2
    rw [Real.sq_sqrt (by positivity)] at hy2
    exact_mod_cast (show (1000000:ℝ) ≤ X by linarith)
  have h4 : 4 ≤ X := by omega
  have hB : 0.08*(√(X:ℝ))^2 ≤ B X := by
    rw [Real.sq_sqrt (by positivity)]
    exact B_lower hX
  apply incompatible hy (by exact_mod_cast hp : (0:ℝ) < ↑(2^e : ℕ)) hpy hmu
    hB (Q_lower h4 hy) (Q_upper h4)
  have hs := smooth X (by omega)
  rw [split_sum,signed_square h4,abs_le] at hs
  have hr := abs_le.mp (rem_bound (X:=X) (by exact_mod_cast (show 1 ≤ X by omega)) hy)
  have ha := abs_le.mp (prime_err hc)
  rw [abs_le]
  constructor <;> linarith only [ha,hr,hs,hL,hPL]

end GilH2
end

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3.H2 := by
  intro N hN e hp
  by_cases he : e ≤ 13
  · exact GilH2.small hN he
  · exact GilH2.large hN (by omega) hp
