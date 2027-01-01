import OMAReductions.R_oeis_a341685_R1_H2_R1
import Mathlib

open Finset

namespace BlockB

lemma digits (x : ℕ) (s : List ℕ) (hs : ∀ d ∈ s, d < 3) :
    x % 3^s.length = Nat.ofDigits 3 s ↔
      ∀ j ∈ range s.length, x / 3^j % 3 = s.getD j 0 := by
  induction s generalizing x with
  | nil => simp [Nat.mod_one]
  | cons d s ih =>
    have hd : d < 3 := hs _ (by simp)
    have tail := ih (x/3) (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    rw [List.length_cons, pow_succ', Nat.mod_mul, Nat.ofDigits_cons]
    constructor
    · intro h j hj
      rw [mem_range] at hj
      cases j with
      | zero =>
        have first : x%3 = d := by omega
        simpa using first
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, List.getD_cons_succ]
        exact tail.mp (by omega) j (mem_range.mpr (by omega))
    · intro all
      have head : x%3 = d := by simpa using all 0 (by simp)
      have rest : x/3 % 3^s.length = Nat.ofDigits 3 s := by
        apply tail.mpr
        intro j hj
        rw [Nat.div_div_eq_div_mul, ← pow_succ', ← List.getD_cons_succ (x:=d)]
        exact all (j+1) (by simpa using hj)
      rw [head,rest]



lemma many (k n : ℕ) (h : 3*k ≤ n) : 3^k ∣ n.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
  omega

lemma cut (u v : ℕ) (h : u ≤ v) :
    (∑ m ∈ range (3*v), m.factorial) % 3^u = (∑ m ∈ range (3*u), m.factorial) % 3^u := by
  symm
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_sum,Nat.cast_sum]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [ZMod.natCast_eq_zero_iff]
  simp only [mem_range] at hi
  exact many u i (by omega)

theorem window (s : List ℕ) (hs : ∀ d ∈ s, d < 3) (i : ℕ) :
    (∑ m ∈ range (3*(i+s.length)), m.factorial) / 3^i % 3^s.length = Nat.ofDigits 3 s ↔
       ∀ j ∈ range s.length,
         ((∑ m ∈ range (3*(i+j+1)), m.factorial) / 3^(i+j)) % 3 = s.getD j 0 := by
  rw [digits _ _ hs]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [mem_range] at hj
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mod_mul_right_div_self, ← pow_succ,
    cut _ _ (by omega : i+j+1 ≤ i+s.length), pow_succ, Nat.mod_mul_right_div_self]

end BlockB

theorem OMA.solution : OMA.R_oeis_a341685_R1_H2_R1.H3 := BlockB.window
