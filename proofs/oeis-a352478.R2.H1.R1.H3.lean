import OMAReductions.R_oeis_a352478_R2_H1_R1
import Mathlib

open Matrix Finset

theorem OMA.solution : OMA.R_oeis_a352478_R2_H1_R1.H3 := by
  intro n h e f fe fr ef c w B
  have regroup (g : Fin h → ℚ) :
      (∑ j, g (f j)) = ∑ k, w k * g k := by
    calc
      _ = ∑ j, ∑ k, if f j = k then g k else 0 := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro k _
        have test (j : Fin n) : f j = k ↔ e k = j ∨ (e k).rev = j := by
          refine ⟨fun eq => ?_,?_⟩
          · subst k
            rcases ef j with r|r
            · exact Or.inl r
            · exact Or.inr (by rw [r,Fin.rev_rev])
          · rintro (r|r)
            · rw [←r,fe]
            · rw [←r,fr,fe]
        by_cases b : (e k).rev = e k
        · simp [test,b,w]
        have separate (j : Fin n) : (if f j = k then g k else 0) =
            (if e k = j then g k else 0)+(if (e k).rev = j then g k else 0) := by
          by_cases a : e k = j
          · subst j; simp [fe,b]
          · simp [test,a]
        simp [separate,sum_add_distrib,w,b,two_mul]
  have cf (j : Fin n) : c j = c (e (f j)) := by
    rcases ef j with b|b
    · rw [b]
    · rw [b]; simp [c,eq_comm]
  rw [regroup (fun i => ∑ j, (B i (f j)*c j)^2)]
  apply sum_congr rfl
  intro k _
  have r := regroup (fun j => (B k j*c (e j))^2)
  simp_rw [show ∀ j, c (e (f j)) = c j from fun j => (cf j).symm] at r
  rw [r,Finset.mul_sum]
  simp only [mul_assoc]

