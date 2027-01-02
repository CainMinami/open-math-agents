import OMAStatements.S_oeis_a007770
import Mathlib

/-! First reduction of A007770 (infinitely many happy primes).

Write `M d k = #{n < 10^d : sumSqDigits n = k}` and `P d k = #{p < 10^d : p prime, sumSqDigits p = k}`,
and let the window be `|k - 28.5 d| <= 14` (i.e. `57 d <= 2 k + 28` and `2 k <= 57 d + 28`), the mean of
`sumSqDigits` over the `d`-digit strings `n < 10^d` being `28.5 d`.

* `H1` is the digit model: for `d >= 10` and `k` in the window, `M d k >= 10^d / (1000 d^2)`.  (The true size
  of `M d k` near the mean is about `10^d / (67 sqrt d)`, so `H1` is a weak local central limit bound.)
* `H2` says primes follow the digit model at the mean: `M d k <= 10 d * P d k`, i.e. `P d k >= M d k / (10 d)`
  where the expected size is `M d k / (d log 10)`.  This is the direction of the digit-sum theorems along primes
  (Mauduit and Rivat 2010 for the sum of digits; Martin, Mauduit and Rivat 2014, 2015, 2019 for strongly
  q-additive functions such as the sum of squared digits); the constants here are ours, not quoted.

Together they make `P d k >= 10^d / (10^4 d^3) >= 1` for every `d >= 10` and `k` in the window, so such a prime
exists.  Taking `k = 10^j` and `d = (2 * 10^j + 28) / 57` puts `k` in the window; `sumSqDigits (10^j) = 1`, so
that prime is happy, and distinct `j` give distinct primes: infinitely many happy primes.
-/

namespace OMA.R_oeis_a007770_R2
open OMA.S_oeis_a007770

/-- Digit model count: for `d >= 10` and `k` within 14 of the mean `28.5 d`, at least `10^d / (1000 d^2)`
of the numbers below `10^d` have digit-square sum `k`. -/
def H1 : Prop :=
  ∀ d k : ℕ, 10 ≤ d → 57 * d ≤ 2 * k + 28 → 2 * k ≤ 57 * d + 28 →
    10 ^ d ≤ 1000 * d ^ 2 * ((Finset.range (10 ^ d)).filter (fun n => sumSqDigits n = k)).card

/-- Primes follow the digit model at the mean: at most `10 d` numbers per prime in the window,
i.e. the prime count is at least `1 / (10 d)` of the digit-model count. -/
def H2 : Prop :=
  ∀ d k : ℕ, 10 ≤ d → 57 * d ≤ 2 * k + 28 → 2 * k ≤ 57 * d + 28 →
    ((Finset.range (10 ^ d)).filter (fun n => sumSqDigits n = k)).card ≤
      10 * d * ((Finset.range (10 ^ d)).filter (fun n => n.Prime ∧ sumSqDigits n = k)).card

lemma ten_pow_ge (d : ℕ) (h : 10 ≤ d) : 10000 * d ^ 3 ≤ 10 ^ d := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 10 := ⟨d - 10, by omega⟩
  clear h
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : t + 1 + 10 = (t + 10) + 1 := by omega
    have step : (t + 1 + 10 : ℕ) ^ 3 ≤ 10 * (t + 10) ^ 3 := by
      have h2 : (t + 1 + 10 : ℕ) ≤ 2 * (t + 10) := by omega
      calc (t + 1 + 10 : ℕ) ^ 3 ≤ (2 * (t + 10)) ^ 3 := Nat.pow_le_pow_left h2 3
        _ = 8 * (t + 10) ^ 3 := by ring
        _ ≤ 10 * (t + 10) ^ 3 := by
          have : 0 ≤ (t + 10 : ℕ) ^ 3 := Nat.zero_le _
          omega
    calc 10000 * (t + 1 + 10) ^ 3 ≤ 10000 * (10 * (t + 10) ^ 3) :=
          Nat.mul_le_mul_left _ step
      _ = 10 * (10000 * (t + 10) ^ 3) := by ring
      _ ≤ 10 * 10 ^ (t + 10) := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (t + 1 + 10) := by rw [e]; exact (pow_succ' 10 (t + 10)).symm

lemma digits_ten_pow (j : ℕ) : Nat.digits 10 (10 ^ j) = List.replicate j 0 ++ [1] := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hsplit : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ]; ring
    rw [hsplit, Nat.digits_of_two_le_of_pos (b := 10) (n := 10 * 10 ^ j) (by norm_num)
      (by positivity : 0 < 10 * 10 ^ j)]
    have e1 : 10 * 10 ^ j % 10 = 0 := by
      rw [Nat.mul_mod_right]
    have e2 : 10 * 10 ^ j / 10 = 10 ^ j := Nat.mul_div_cancel_left _ (by norm_num)
    rw [e1, e2, ih, List.replicate_succ]
    rfl

lemma sumSqDigits_ten_pow (j : ℕ) : sumSqDigits (10 ^ j) = 1 := by
  rw [sumSqDigits, digits_ten_pow]
  simp

lemma exists_prime (h1 : H1) (h2 : H2) (d k : ℕ) (hd : 10 ≤ d)
    (hl : 57 * d ≤ 2 * k + 28) (hr : 2 * k ≤ 57 * d + 28) :
    ∃ p, p < 10 ^ d ∧ p.Prime ∧ sumSqDigits p = k := by
  have a := h1 d k hd hl hr
  have b := h2 d k hd hl hr
  have key : 10 ^ d ≤ 10000 * d ^ 3 * ((Finset.range (10 ^ d)).filter
      (fun n => n.Prime ∧ sumSqDigits n = k)).card := by
    calc 10 ^ d ≤ 1000 * d ^ 2 *
          ((Finset.range (10 ^ d)).filter (fun n => sumSqDigits n = k)).card := a
      _ ≤ 1000 * d ^ 2 * (10 * d * ((Finset.range (10 ^ d)).filter
            (fun n => n.Prime ∧ sumSqDigits n = k)).card) := by
          exact Nat.mul_le_mul_left _ b
      _ = 10000 * d ^ 3 * ((Finset.range (10 ^ d)).filter
            (fun n => n.Prime ∧ sumSqDigits n = k)).card := by ring
  have le := ten_pow_ge d hd
  have hP : 0 < ((Finset.range (10 ^ d)).filter (fun n => n.Prime ∧ sumSqDigits n = k)).card := by
    by_contra h
    have h0 : ((Finset.range (10 ^ d)).filter (fun n => n.Prime ∧ sumSqDigits n = k)).card = 0 := by omega
    rw [h0, mul_zero] at key
    have : 0 < 10 ^ d := by positivity
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
  rw [Finset.mem_filter] at hp
  exact ⟨p, by simpa using hp.1, hp.2.1, hp.2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007770.main := by
  intro h1 h2
  have hd : ∀ j, 10 ≤ (2 * 10 ^ (j + 3) + 28) / 57 := by
    intro j
    have h1000 : 1000 ≤ 10 ^ (j + 3) := by
      calc 1000 = 10 ^ 3 := by norm_num
        _ ≤ 10 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 57)).mpr (by omega)
  have hwin : ∀ j, 57 * ((2 * 10 ^ (j + 3) + 28) / 57) ≤ 2 * 10 ^ (j + 3) + 28 ∧
      2 * 10 ^ (j + 3) ≤ 57 * ((2 * 10 ^ (j + 3) + 28) / 57) + 28 := by
    intro j
    have hm := Nat.div_add_mod (2 * 10 ^ (j + 3) + 28) 57
    have hlt := Nat.mod_lt (2 * 10 ^ (j + 3) + 28) (by norm_num : 0 < 57)
    constructor <;> omega
  have ex : ∀ j, ∃ p, p < 10 ^ ((2 * 10 ^ (j + 3) + 28) / 57) ∧ p.Prime ∧
      sumSqDigits p = 10 ^ (j + 3) := fun j =>
    exists_prime h1 h2 ((2 * 10 ^ (j + 3) + 28) / 57) (10 ^ (j + 3)) (hd j) (hwin j).1 (hwin j).2
  choose f hf using ex
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro a b hab
    have h1' : sumSqDigits (f a) = sumSqDigits (f b) := by rw [hab]
    rw [(hf a).2.2, (hf b).2.2] at h1'
    have h2' : a + 3 = b + 3 := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h1'
    omega
  · intro j
    refine ⟨(hf j).2.1, ?_⟩
    have h1le : 1 ≤ f j := le_trans (by norm_num) (hf j).2.1.two_le
    refine ⟨h1le, 2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [(hf j).2.2, sumSqDigits_ten_pow]

end OMA.R_oeis_a007770_R2
