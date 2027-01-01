import OMAReductions.R_oeis_a385613_R1_H2_R1_H2_R1_H2_R1

namespace OMA.Orbit385613
open OMA.S_oeis_a385613

-- Odd composite iterates can be large, but have small factor witnesses.
def composite (n : ℕ) : Bool :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,71,73,101,103,107,
    139,181,227,233,317,1279,1297,1889,2251].any fun d => 2 ≤ d && d < n && n % d == 0

lemma notPrime {n : ℕ} (h : composite n = true) : ¬ n.Prime := by
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd.2) hd.1.1 hd.1.2

-- A balanced trial division tree keeps the reduction depth logarithmic.
def clearRange (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | k+1, a => n < a*a || (clearRange n k a && clearRange n k (a + 2^k))

lemma clear_correct {n d : ℕ} (h : d ∣ n) (hs : d^2 ≤ n) (k a : ℕ)
    (lo : a ≤ d) (hi : d < a + 2^k) : clearRange n k a = false := by
  induction k generalizing a with
  | zero =>
    have : a = d := by simp at hi; omega
    simp [clearRange, this, Nat.mod_eq_zero_of_dvd h]
  | succ k ih =>
    have ha : a*a ≤ n := by nlinarith
    rw [pow_succ] at hi
    by_cases hc : d < a + 2^k
    · simp [clearRange, not_lt.mpr ha, ih a lo hc]
    · simp [clearRange, not_lt.mpr ha, ih (a+2^k) (by omega) (by omega)]

def test (k n : ℕ) := 2 ≤ n && n < (2 + 2^k)^2 && clearRange n k 2

lemma correct {k n : ℕ} (h : test k n = true) : n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have he := clear_correct (Nat.minFac_dvd n) hs k 2 hm.two_le (by
    by_contra! hle
    exact h.1.2.not_ge ((Nat.pow_le_pow_left hle 2).trans hs))
  simp [he] at h


def visit (b : ℕ) : ℕ → ℕ → Bool
  | 0, x => x ≤ b || x == 122827
  | k+1, x =>
    if x ≤ b ∨ x = 122827 then true
    else if x % 2 = 0 then visit b k (x/3)
    else if composite x then visit b k (x-1)
    else test 10 x && visit b k (x^2-1)

lemma reaches {b k x : ℕ} (h : visit b k x = true) :
    ∃ i, f^[i] x ≤ b ∨ f^[i] x = 122827 := by
  induction k generalizing x with
  | zero =>
    exact ⟨0, by simpa [visit] using h⟩
  | succ k ih =>
    rw [visit] at h
    split at h
    · exact ⟨0, by assumption⟩
    suffices hnext : visit b k (f x) = true by
      obtain ⟨i,hi⟩ := ih hnext
      exact ⟨i+1, by simpa only [Function.iterate_succ_apply] using hi⟩
    split at h
    · rename_i he
      simpa [f, Nat.odd_iff, Nat.even_iff, he] using h
    · rename_i he
      have ho : Odd x := Nat.odd_iff.mpr (by omega)
      split at h
      · rename_i hc
        simpa [f, notPrime hc, Nat.even_iff, he] using h
      · obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
        simpa [f, correct hp, ho] using ht

def run (u : ℕ) : Bool :=
  if u % 6 = 1 ∨ u % 6 = 5 then
    composite (3*u+2) || visit (3*u+2) 70 ((u^2+u+(u+1)/3)/3)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma table : ((List.range 556).all fun i => run (557+i)) = true := by decide +kernel

end OMA.Orbit385613

open OMA.Orbit385613 in
theorem OMA.solution : OMA.R_oeis_a385613_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hu hp hr
  have h := List.all_eq_true.mp table (u-557) (List.mem_range.mpr (by omega))
  rw [show 557 + (u-557) = u by omega, run, if_pos hr, Bool.or_eq_true] at h
  exact reaches (h.resolve_left fun hc => notPrime hc hp)
