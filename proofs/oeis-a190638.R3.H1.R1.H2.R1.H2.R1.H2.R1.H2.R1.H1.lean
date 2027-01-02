import OMAReductions.R_oeis_a190638_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a190638.R3.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

The divisibility hypothesis already fails for cubes: `p ^ 3` never divides `2 ^ (p - 1) - 1` in the window.
-/

namespace P_oeis_a190638_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma all : ∀ p ∈ List.range' 1201 1200, (!(Nat.beq ((2 ^ (p - 1) - 1) % p ^ 3) 0)) = true :=
  up_sound (f := fun p => (!(Nat.beq ((2 ^ (p - 1) - 1) % p ^ 3) 0))) (by decide +kernel)

end P_oeis_a190638_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a190638_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p e h1 h2 _ he hd _ _
  exfalso
  have h := P_oeis_a190638_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.all p (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have h3 : p ^ 3 ∣ 2 ^ (p - 1) - 1 := (pow_dvd_pow p (by omega)).trans hd
  rw [Nat.mod_eq_zero_of_dvd h3] at h
  exact absurd h (by decide)
