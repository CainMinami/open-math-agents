import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a338790.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

For `n % 4 = 2` in the window, `sigma n` is a square only when `n` is squarefree.
-/

namespace P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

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

def ok (n : ℕ) : Bool :=
  !(Nat.beq (n % 4) 2) || !(Nat.beq (Nat.sqrt (sd n n) * Nat.sqrt (sd n n)) (sd n n)) ||
    (List.range' 2 33).all (fun d => !(Nat.beq (n % (d * d)) 0))

set_option maxRecDepth 20000 in
lemma all : ∀ n ∈ List.range' 601 600, ok n = true :=
  up_sound (f := fun n => ok n) (by decide +kernel)

end P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro n h1 h2 h3 ⟨q, hq, hqn⟩ h4 _ _
  exfalso
  have h := P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.all n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hs : P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.sd n n = OMA.S_oeis_a338790.rad n * OMA.S_oeis_a338790.rad n := by
    rw [← P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.sum_divisors, ← ArithmeticFunction.sigma_one_apply, ← h4, sq]
  have e1 : Nat.beq (n % 4) 2 = true := by rw [Nat.beq_eq]; exact h3
  have e2 : Nat.beq (Nat.sqrt (P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.sd n n) * Nat.sqrt (P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.sd n n)) (P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.sd n n) = true := by
    rw [Nat.beq_eq, hs, Nat.sqrt_eq]
  rw [P_oeis_a338790_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.ok, e1, e2] at h
  simp only [Bool.not_true, Bool.false_or] at h
  have hle : q ^ 2 ≤ n := Nat.le_of_dvd (by omega) hqn
  have h5 : q < 35 := by nlinarith
  have h6 := List.all_eq_true.1 h q (List.mem_range'_1.2 ⟨hq.two_le, by omega⟩)
  have h7 : Nat.beq (n % (q * q)) 0 = true := by
    rw [Nat.beq_eq, ← sq]; exact Nat.mod_eq_zero_of_dvd hqn
  rw [h7] at h6
  exact absurd h6 (by decide)
