import OMAStatements.S_oeis_a351889_c2
import Mathlib.Init

open OMA.S_oeis_a351889_c2

private theorem slide (u : Nat → Nat) (t n : Nat) :
    u t + window u (t+1) n = window u t n + u (t+n) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window]
    rw [show t+1+n = t+(n+1) by omega]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a351889_c2.main := by
  intro n u hn hz ho hb hr
  have pure (t : Nat) : u (t+n+1) = u t := by
    have he := slide u t n
    have h₁ := hr t
    have h₂ := hr (t+1)
    have h₃ := hb t
    rw [show t+1+n = t+n+1 by omega] at h₂
    omega
  refine ⟨pure,?_⟩
  rintro p hp ⟨N,hper⟩
  have allP (t : Nat) : u (t+p) = u t := by
    induction N with
    | zero => exact hper t (by omega)
    | succ N ih =>
      apply ih
      intro k hk
      have he := hper (k+n+1) (by omega)
      rw [show k+n+1+p = k+p+n+1 by omega, pure, pure] at he
      exact he
  by_cases h : p < n
  · have he := allP (n-1-p)
    rw [show n-1-p+p = n-1 by omega, ho, hz _ (by omega)] at he
    contradiction
  by_cases he : p = n
  · subst p
    have hconst (j : Nat) : u j = 0 := by
      induction j with
      | zero => exact hz _ (by omega)
      | succ j ih =>
        rw [← allP (j+1), show j+1+n = j+n+1 by omega, pure, ih]
    have := hconst (n-1)
    omega
  omega
