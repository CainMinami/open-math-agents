import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

No odd number in the window is perfect: the kernel sums the divisors of each one.
-/

namespace P_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- `f` holds on `lo, ..., lo + c - 1`; recursion on `c` keeps the arguments small for the kernel. -/
def up (f : ℕ → Bool) (lo c : ℕ) : Bool := Nat.rec true (fun i r => f (lo + i) && r) c

lemma up_sound {f : ℕ → Bool} {lo c : ℕ} (h : up f lo c = true) :
    ∀ n ∈ List.range' lo c, f n = true := by
  induction c with
  | zero => intro n hn; simp at hn
  | succ c ih =>
    intro n hn
    have h' : (f (lo + c) && up f lo c) = true := h
    rw [Bool.and_eq_true] at h'
    have hn' := List.mem_range'_1.1 hn
    rcases Nat.lt_or_ge n (lo + c) with h1 | h1
    · exact ih h'.2 n (List.mem_range'_1.2 ⟨hn'.1, h1⟩)
    · have : n = lo + c := by omega
      rw [this]; exact h'.1

/-- Sum of the divisors `i ≤ k` of `n`, by plain recursion so that the kernel can run it. -/
def sd (n k : ℕ) : ℕ :=
  Nat.rec 0 (fun i s => cond (Nat.beq (n % (i + 1)) 0) (s + (i + 1)) s) k

lemma sd_succ (n k : ℕ) :
    sd n (k + 1) = cond (Nat.beq (n % (k + 1)) 0) (sd n k + (k + 1)) (sd n k) := rfl

lemma sd_eq (n k : ℕ) : sd n k = ∑ i ∈ Finset.range k, if (1 + i) ∣ n then 1 + i else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sd_succ, Finset.sum_range_succ, ← ih, Nat.add_comm 1 k]
    by_cases h : (k + 1) ∣ n
    · have : Nat.beq (n % (k + 1)) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd h
      rw [this, if_pos h]; rfl
    · have : Nat.beq (n % (k + 1)) 0 = false := by
        rw [Bool.eq_false_iff]; intro hh
        rw [Nat.beq_eq] at hh
        exact h (Nat.dvd_of_mod_eq_zero hh)
      rw [this, if_neg h]; rfl

lemma sum_divisors (n : ℕ) : ∑ d ∈ n.divisors, d = sd n n := by
  rw [sd_eq, Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  rfl

set_option maxRecDepth 20000 in
lemma all : ∀ n ∈ List.range' 1201 1200, (Nat.beq (n % 2) 0 || !(Nat.beq (sd n n) (2 * n))) = true :=
  up_sound (f := fun n => (Nat.beq (n % 2) 0 || !(Nat.beq (sd n n) (2 * n)))) (by decide +kernel)

lemma no_perfect (n : ℕ) (h1 : 1201 ≤ n) (h2 : n < 2401) (ho : Odd n) (hp : n.Perfect) : False := by
  have h := all n (List.mem_range'_1.2 ⟨h1, h2⟩)
  have h3 : sd n n = 2 * n := by
    rw [← sum_divisors]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).1 hp
  have h4 := Nat.odd_iff.1 ho
  have e1 : Nat.beq (sd n n) (2 * n) = true := by rw [Nat.beq_eq]; exact h3
  rw [e1, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h
  · omega
  · exact absurd h (by decide)

end P_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n q k m h1 h2 ho hp
  exact (P_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.no_perfect n (by omega) (by omega) ho hp).elim
