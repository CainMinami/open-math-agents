import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- In the interval 1232 < n <= 2464, only n = 2322 has a listed remainder mod 39366.
   Certify ternary digit 10 of 2^2322 directly. -/

private lemma hasTwo (x i : ℕ) (h : x / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 x := by
  rw [← Nat.getD_digits x i (by decide : 2 ≤ 3)] at h
  by_cases hi : i < (Nat.digits 3 x).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact h ▸ List.getElem_mem hi
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (Nat.digits 3 x).length ≤ i)] at h

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm _
  rw [Nat.mod_eq_of_lt (show n < 39366 by omega)] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have h2322 : n = 2322 := by omega
  subst h2322
  exact hasTwo _ 10 (by decide +kernel)
