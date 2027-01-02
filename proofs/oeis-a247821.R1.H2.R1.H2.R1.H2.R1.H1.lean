import OMAReductions.R_oeis_a247821_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a247821.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

`sigma m` is below `2187` and never `81`, `625` or `729`, the only candidates for `r ^ e`.
-/

namespace P_oeis_a247821_R1_H2_R1_H2_R1_H2_R1_H1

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
lemma all : ∀ m ∈ List.range' 301 300, (Nat.beq (m % 2) 0 || (Nat.blt (sd m m) 2187 &&
    !(Nat.beq (sd m m) 81) && !(Nat.beq (sd m m) 625) && !(Nat.beq (sd m m) 729))) = true :=
  up_sound (f := fun m => (Nat.beq (m % 2) 0 || (Nat.blt (sd m m) 2187 &&
    !(Nat.beq (sd m m) 81) && !(Nat.beq (sd m m) 625) && !(Nat.beq (sd m m) 729)))) (by decide +kernel)

end P_oeis_a247821_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m r e h1 h2 ho _ _ hr hro hee he h3 _ _ _
  exfalso
  have h := P_oeis_a247821_R1_H2_R1_H2_R1_H2_R1_H1.all m (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [ArithmeticFunction.sigma_one_apply, P_oeis_a247821_R1_H2_R1_H2_R1_H2_R1_H1.sum_divisors] at h3
  rw [h3] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq] at h
  have h4 := Nat.odd_iff.1 ho
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h.resolve_left (by omega)
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hro with ⟨j, rfl⟩; omega
  have he7 : e < 7 := by
    by_contra hh
    have h5 : 3 ^ 7 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 3 ^ e ≤ r ^ e := Nat.pow_le_pow_left hr3 e
    norm_num at h5; omega
  have hr7 : r < 7 := by
    by_contra hh
    have h5 : r ^ 4 ≤ r ^ e := Nat.pow_le_pow_right (by omega) he
    have h6 : 7 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h6; omega
  have e5 : e ≠ 5 := by rintro rfl; revert hee; decide
  have r4 : r ≠ 4 := by rintro rfl; revert hro; decide
  have r6 : r ≠ 6 := by rintro rfl; revert hro; decide
  have : r = 3 ∨ r = 5 := by omega
  have : e = 4 ∨ e = 6 := by omega
  rcases ‹r = 3 ∨ r = 5› with rfl | rfl <;> rcases ‹e = 4 ∨ e = 6› with rfl | rfl <;> omega
