import OMAReductions.R_oeis_a141833_R1_H2_R2
import Mathlib

/-! The last nonzero Euclidean quotient is at least two. -/

open OMA.S_oeis_a141833

private theorem last_large (f a b : ℕ) (hb : 0 < b) (ha : b < a) (hf : b ≤ f) :
    2 ≤ (quotsAux f a b).foldr max 0 := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    rw [quotsAux, if_neg hb.ne', List.foldr_cons]
    by_cases hz : a%b = 0
    · apply le_max_of_le_left
      apply (Nat.le_div_iff_mul_le hb).mpr
      obtain ⟨t,he⟩ := Nat.dvd_of_mod_eq_zero hz
      have ht : 2 ≤ t := by
        by_contra! h
        have := Nat.mul_le_mul_left b (by omega : t ≤ 1)
        nlinarith
      nlinarith
    · exact le_max_of_le_right (ih b (a%b) (by omega) (Nat.mod_lt _ hb)
        (by have := Nat.mod_lt a hb; omega))

theorem lower : ∀ n : ℕ, 2 ≤ n → 2 ≤ zar n := by
  intro n hn
  let S := {v | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 = v}
  have ne : S.Nonempty := ⟨_,1,by decide,hn,Nat.coprime_one_left _,rfl⟩
  obtain ⟨k,hk,hl,_,he⟩ := Nat.sInf_mem ne
  exact (last_large k n k hk hl le_rfl).trans_eq he

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R2.H1 := lower
