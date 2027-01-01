import OMAReductions.R_e_3mfd_homeo_np_R1
import Mathlib

open OMA.S_e_3mfd_homeo_np
open OMA.R_e_3mfd_homeo_np_R1

private theorem rep_cons_inj {m n : ℕ} {x y : List Bool}
    (h : List.replicate m true ++ false :: x = List.replicate n true ++ false :: y) :
    m = n ∧ x = y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hxy⟩ := ih h
      exact ⟨rfl, hxy⟩

theorem OMA.solution : OMA.R_e_3mfd_homeo_np_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (rep_cons_inj h).2
  · intro x
    simp [pack]
    omega
  · intro w v
    simp [fixedBits]
  · intro T
    exact ⟨Homeomorph.refl _⟩
  · intro T U ⟨e⟩
    exact ⟨e.symm⟩
