import OMAReductions.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step oeis-a333512.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
Credit: @Nocitule

Five digits force `b ≤ 5`; the remaining cases are checked directly.
-/

namespace P_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

set_option maxRecDepth 20000 in
lemma all : ∀ n ∈ List.range' 901 300, ∀ b ∈ List.range' 2 4, ∃ i ∈ List.range' 0 4,
    (Nat.digits (b + i) n).reverse ≠ Nat.digits (b + i) n := by decide +kernel

end P_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n b h1 h2 _ hb h5 _ _ _ h
  have h6 : b ^ 4 ≤ n := by
    have h7 : 4 < (Nat.digits b n).length := by omega
    rwa [Nat.lt_digits_length_iff (by omega)] at h7
  have h8 : b < 6 := by
    by_contra h9
    have : 6 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at this; omega
  obtain ⟨i, hi, hne⟩ := P_oeis_a333512_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.all n (List.mem_range'_1.2 ⟨by omega, by omega⟩) b
    (List.mem_range'_1.2 ⟨hb, by omega⟩)
  exact hne (h i (by have := (List.mem_range'_1.1 hi).2; omega))
