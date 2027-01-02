import OMAReductions.R_oeis_a243700_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a243700 Finset

theorem OMA.solution : OMA.R_oeis_a243700_R1_H3_R1_H1_R1.H3 := by
  intro a ha least n u v hu hun hnv fu fn fv
  obtain ⟨_,_,pos,inj,dv⟩ := ha
  have noSkip (x : ℕ) : ∀ k m : ℕ, x < k → k < m →
      (∀ j ∈ Ico 1 k, a j ≠ k) → a m = x → False := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro k m hx hm fk e
      have hp := pos m (by omega)
      have new (j : ℕ) (hj : j ∈ Ico 1 k) : a j ≠ x := by
        obtain ⟨jp,jl⟩ := mem_Ico.mp hj
        intro he
        have := inj j m jp (by omega) (he.trans e.symm)
        omega
      have good := dv m (by omega)
      rw [e] at good
      have le := least k (by omega) fk x (by omega) hx.ne new (fun _ => good)
      have ne : a k ≠ x := by
        intro h
        have := inj k m (by omega) (by omega) (h.trans e.symm)
        omega
      exact ih (a k) (lt_of_le_of_ne le ne) x k (lt_of_le_of_ne le ne) hx
        (fun j hj => new j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans hx⟩)) rfl
  constructor
  · exact le_of_not_gt (fun h => noSkip (a n) u n h hun fu rfl)
  · exact least n (by omega) fn v (by omega) hnv.ne'
      (fun j hj => fv j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans hnv⟩))
      (by omega)

