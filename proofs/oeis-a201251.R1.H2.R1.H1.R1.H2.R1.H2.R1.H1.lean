import OMAReductions.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a201251.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

No prime septuplet of this shape starts in the window.
-/

namespace P_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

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

/-- `n` has a proper divisor among the primes up to 61. -/
def hs (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].any
    (fun d => Nat.blt d n && Nat.beq (n % d) 0)

lemma hs_sound {n : ℕ} (h : hs n = true) : ¬ n.Prime := by
  intro hp
  obtain ⟨d, hd, hd2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hd2
  have h2 : 2 ≤ d := (by decide : ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61], 2 ≤ d) d hd
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd2.2) with h | h <;> omega

set_option maxRecDepth 20000 in
lemma all : ∀ p ∈ List.range' 601 600, (hs p || hs (p + 2) || hs (p + 8) || hs (p + 12) ||
    hs (p + 14) || hs (p + 18) || hs (p + 20)) = true :=
  up_sound (f := fun p => (hs p || hs (p + 2) || hs (p + 8) || hs (p + 12) ||
    hs (p + 14) || hs (p + 18) || hs (p + 20))) (by decide +kernel)

end P_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q h1 h2 hp
  exfalso
  have h := P_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.all p (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true] at h
  obtain ⟨a, b, c, d, e, f, g⟩ := hp
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  all_goals exact absurd (by assumption) (P_oeis_a201251_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.hs_sound h)
