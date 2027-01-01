import OMAReductions.R_oeis_a121111_R1_H2_R1
import Mathlib

-- OEIS A121111, odd branch of @djinyus's reduction after @gblacher2.
namespace OMA.R_oeis_a121111_R1_H2_R1_H2_R1

open OMA.S_oeis_a121111

-- Unlike dp, this counts leading zeros within the block.
private def block : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => n % 10 * block k (n / 10)

private lemma splitBlock (k x t : ℕ) (hx : x < 10^k) (ht : 0 < t) :
    dp (x + 10^k * t) = block k x * dp t := by
  induction k generalizing x with
  | zero =>
    have hz : x = 0 := by simpa using hx
    simp [hz, block]
  | succ k ih =>
    have step (n : ℕ) (hn : 0 < n) : dp n = n % 10 * dp (n / 10) := by
      unfold dp
      rw [Nat.digits_def' (by decide : 1 < 10) hn, List.prod_cons]
    rw [step _ (by positivity), show 10^(k+1) * t = 10 * (10^k * t) by ring,
      show (x + 10 * (10^k * t)) % 10 = x % 10 by omega,
      show (x + 10 * (10^k * t)) / 10 = x / 10 + 10^k * t by omega,
      ih _ (by rw [pow_succ] at hx; omega), block, mul_assoc]

-- Of the 512 multiples of 5^9 below 10^9, only 193359375 has all digits odd.
private lemma residues : (List.range 512).all (fun r =>
    decide (if r = 99 then block 9 (1953125 * r) = 382725
      else 10 ∣ block 9 (1953125 * r))) = true := by decide +kernel

private lemma endsZero {q : ℕ} (h : 10 ∣ q) : dp^[9] q < 10 := by
  by_cases z : q = 0
  · subst q
    decide +kernel
  have eq : dp q = 0 := by
    unfold dp
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero z),
      List.prod_cons, Nat.mod_eq_zero_of_dvd h, zero_mul]
  rw [Function.iterate_succ_apply dp 8, eq]
  decide +kernel

set_option maxHeartbeats 1600000 in
private lemma shortInputs : (List.range 512).all (fun t =>
    decide (dp^[10] (1953125 * t) < 10)) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private lemma smallBox : (List.range 8).all (fun a =>
    (List.range 8).all (fun b => (List.range 8).all (fun c =>
      decide (dp^[10] (3^a * 5^(b+1) * 7^c) < 10)))) = true := by decide +kernel

/-- At most eight factors of five, with at least one large remaining exponent. -/
def H1 : Prop := ∀ a b c : ℕ, b < 8 → (8 ≤ a ∨ 8 ≤ c) →
  dp^[10] (3^a * 5^(b+1) * 7^c) < 10

/-- Only one residue of the cofactor survives. Remove the entire suffix in one step. -/
def H2 : Prop := ∀ a b c : ℕ, let t := 3^a * 5^b * 7^c;
  512 ≤ t → t % 512 = 99 → dp^[9] (382725 * dp (t / 512)) < 10

theorem main : H1 → H2 → OMA.R_oeis_a121111_R1_H2_R1.H2 := by
  intro hlow hhigh a b c
  by_cases small : b < 8
  · by_cases big : 8 ≤ a ∨ 8 ≤ c
    · exact hlow a b c small big
    have row := List.all_eq_true.mp smallBox a (List.mem_range.mpr (by omega))
    have col := List.all_eq_true.mp row b (List.mem_range.mpr small)
    exact of_decide_eq_true (List.all_eq_true.mp col c (List.mem_range.mpr (by omega)))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  let t := 3^a * 5^d * 7^c
  have factor : 3^a * 5^(8+d+1) * 7^c = 1953125 * t := by
    dsimp [t]
    rw [show 8+d+1 = 9+d by omega, pow_add]
    ring
  rw [factor]
  by_cases short : t < 512
  · exact of_decide_eq_true (List.all_eq_true.mp shortInputs t (List.mem_range.mpr short))
  have hr := Nat.mod_lt t (by decide : 0 < 512)
  have he : 1953125 * t = 1953125 * (t % 512) + 10^9 * (t / 512) := by
    have := Nat.mod_add_div t 512
    norm_num
    omega
  rw [Function.iterate_succ_apply dp 9, he, splitBlock _ _ _ (by norm_num; omega) (by omega)]
  have cert := of_decide_eq_true
    (List.all_eq_true.mp residues (t % 512) (List.mem_range.mpr hr))
  split at cert
  · rename_i h
    rw [cert]
    exact hhigh a d c (by change 512 ≤ t; omega) h
  · exact endsZero (dvd_mul_of_dvd_left cert _)

end OMA.R_oeis_a121111_R1_H2_R1_H2_R1
