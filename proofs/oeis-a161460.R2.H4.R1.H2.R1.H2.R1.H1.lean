import OMAReductions.R_oeis_a161460_R2_H4_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a161460.R2.H4.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 (new interval proof and verification)
-- Credit: @walterreade (interval split)
-- Credit: Sudharsan Rajendiran (statement)
-- Credit: @science-prince (R2 decomposition)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/oeis-a161460.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330731
-- Credit: @qwe75983 with OpenAI Codex (previous interval)
-- Source: https://oeis.org/A161460
-- Source: https://lefttosolve.com/r/176667
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/reductions/oeis-a161460.R2.H4.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/43400cf6384258b151cf7366d9c9b1bd7d384c81/proofs/oeis-a161460.R2.H4.R1.H2.R1.H1.lean

/-!
# Consecutive divisor counts on a finite interval

Pair each divisor with its complementary divisor. The table stores only
one alternative starting index per relevant input, with zero for skipped
rows. All divisor counts are recomputed by the kernel.
-/

open Finset
namespace PairCounts

private def contribution (n d : ℕ) : ℕ :=
  (if d ≤ n / d then 1 else 0) + (if d < n / d then 1 else 0)

private def count (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => count n b + if n % b = 0 then contribution n b else 0

private lemma total (n B : ℕ) (hn : 0 < n) (hb : n < B * B) :
    count n B = n.divisors.card := by
  have partialSum (b : ℕ) :
      count n b = ∑ d ∈ (range b).filter (· ∣ n), contribution n d := by
    induction b with
    | zero => simp [count]
    | succ b ih =>
      rw [count, ih, sum_filter, sum_filter, sum_range_succ]
      simp only [Nat.dvd_iff_mod_eq_zero]
  rw [partialSum]
  have sub : (range B).filter (· ∣ n) ⊆ n.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
  rw [sum_subset sub (by
    intro d hd out
    have nd := (Nat.mem_divisors.mp hd).1
    have bd : B ≤ d := by simpa [mem_filter, nd] using out
    have lt : n / d < d := by
      have pos : 0 < d := Nat.pos_of_dvd_of_pos nd hn
      exact (Nat.div_lt_iff_lt_mul pos).mpr (hb.trans_le (Nat.mul_le_mul bd bd))
    simp [contribution, not_le.mpr lt, not_lt.mpr lt.le])]
  unfold contribution
  rw [sum_add_distrib, ← Nat.sum_div_divisors n (fun d => if d < n / d then 1 else 0),
    ← sum_add_distrib]
  have ones : n.divisors.card = ∑ _d ∈ n.divisors, (1 : ℕ) := by simp
  rw [ones]
  apply sum_congr rfl
  intro d hd
  have nd := (Nat.mem_divisors.mp hd).1
  rw [Nat.div_div_self nd hn.ne']
  split <;> split <;> omega

private def test (k m : ℕ) : Bool :=
  if m = 0 then
    decide (k = k.sqrt * k.sqrt ∨ k+1 = (k+1).sqrt * (k+1).sqrt ∨
      count k 50 < 4 ∨ count (k+1) 50 < 4 ∨ max (count k 50) (count (k+1) 50) ≤ 8)
  else
    decide (m < 9999 ∧ m ≠ k ∧ count m 100 = count k 50 ∧
      count (m+1) 100 = count (k+1) 50)

private def scan : ℕ → List ℕ → Bool
  | _, [] => true
  | k, m::ms => test k m && scan (k+1) ms

private lemma extract {a k : ℕ} {ms : List ℕ} (ok : scan a ms = true)
    (lo : a ≤ k) (hi : k < a + ms.length) : ∃ m, test k m = true := by
  induction ms generalizing a with
  | nil => simp at hi; omega
  | cons m ms ih =>
    obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : k = a
    · exact ⟨m, e.symm ▸ h⟩
    simp only [List.length_cons] at hi
    exact ih t (by omega) (by omega)
private def witnesses : List ℕ := [
  0,0,0,0,0,0,0,350,0,0,287,0,0,0,455,0,0,0,0,350,0,0,335,0,0,
  0,0,0,671,0,0,0,0,0,95,260,0,0,279,0,0,0,0,350,0,0,0,816,95,350,
  0,0,0,0,111,368,0,0,0,0,0,0,0,0,351,84,0,0,0,0,629,0,0,95,0,
  0,0,0,119,216,0,0,0,252,0,0,111,176,119,0,0,275,84,0,119,216,0,0,287,0,
  0,216,319,3008,0,0,95,0,0,0,0,0,119,384,0,0,0,0,0,1584,0,0,0,0,275,
  0,0,0,0,0,95,0,0,95,819,84,95,0,0,350,0,0,0,216,0,0,275,84,119,0,
  0,176,0,0,629,0,0,0,455,0,0,0,0,275,84,0,287,0,0,216,0,0,0,260,0,
  0,0,0,629,480,0,0,0,0,0,0,0,0,0,0,629,480,0,0,0,0,0,216,287,980,
  0,0,95,350,0,0,0,0,0,0,0,84,0,0,335,648,0,95,735,0,0,0,0,351,350,
  0,0,0,0,0,319,6848,0,0,95,350,0,0,0,0,0,0,0,0,275,260,175,176,95,84,
  95,0,0,351,350,0,0,0,0,350,0,0,0,480,0,0,275,84,119,216,0,0,0,0,351,
  0,0,0,335,0,0,0,0,350,0,0,0,216,0,1551,368,0,0,0,119,384,0,0,0,0,
  0,0,0,0,0,0,0,0,279,0,0,648,0,0,0,0,119,0,0,216,0,0,629,1824,0,
  0,275,0,0,1518,0,0,0,0,1595,0,0,0,95,0,0,0,111,4304,384,0,0,84,95,84,
  119,0,0,84,0,0,0,0,1343,0,0,0,0,0,119,0,0,350,0,0,0,252,0,95,495,
  0,0,0,287,800,0,0,0,216,0,0,351,84,629,0,0,84,0,0,95,0,0,0,455,384,
  0,0,0,0,0,0,1199,0,0,0,95,0,0,350,0,0,0,0,0,0,0,0,0,0,279,
  216,0,0,0,0,0,0,0,351,735,84,0,0,0,648,0,0,287,1280,0,0,0,0,0,0,
  0,175,272,0,629,480,0,0,95,0,0,0,0,384,0,0,95,0,0,351,495,176,0,0,0,
  0,95,84,1919,1512,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,287,252,
  0,0,0,560,0,0,0,0,0,216,0,0,0,0,287,0,0,0,629,480,119,0,0,275,84,
  0,279,0,0,0,0,0,335,648,111,176,0,0,629,480,0,0,279,216,0,0,95,84,95,0,
  0,0,0,119,0,0,0,0,119,384,0,0,0,84,0,0,111,176,629,0,0,0,0,0,539,
  480,0,0,275,0,0,0,275,350,0,0,0,480,119,216,0,0,0,0,95,735,84,0,1007,0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : witnesses.length = 600 ∧ scan 601 witnesses = true := by
  decide +kernel

end PairCounts

open PairCounts

theorem OMA.solution : OMA.R_oeis_a161460_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi hk hk' h1 h2 h3
  obtain ⟨m, hm⟩ := extract checked.2 (k := k) lo (by rw [checked.1]; omega)
  have c := total k 50 (by omega) (by omega)
  have d := total (k+1) 50 (by omega) (by omega)
  unfold test at hm
  split at hm
  · rw [decide_eq_true_eq, c, d] at hm
    rcases hm with e | e | h | h | h
    · exact (hk ⟨_, e⟩).elim
    · exact (hk' ⟨_, e⟩).elim
    all_goals omega
  · rw [decide_eq_true_eq, c, d] at hm
    obtain ⟨bound, ne, a, b⟩ := hm
    rw [total m 100 (by omega) (by omega)] at a
    rw [total (m+1) 100 (by omega) (by omega)] at b
    exact ⟨m, by omega, ne, a, b⟩

