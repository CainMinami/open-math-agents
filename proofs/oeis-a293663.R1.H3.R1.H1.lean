import OMAReductions.R_oeis_a293663_R1_H3_R1
import Mathlib

open OMA.S_oeis_a293663

theorem OMA.solution : OMA.R_oeis_a293663_R1_H3_R1.H1 := by
  intro w hl hd hc
  have lead (d : ℕ) (hm : d ∈ w) : ∃ t : List ℕ, 0 < t.length ∧
      (∀ x ∈ t, x ∈ w) ∧ (d + 10 * Nat.ofDigits 10 t).Prime := by
    obtain ⟨u,v,he⟩ := List.append_of_mem hm
    subst w
    have hh := hc u.length
    rw [List.rotate_append_length_eq, List.cons_append, Nat.ofDigits_cons] at hh
    refine ⟨v ++ u, ?_, ?_, hh⟩
    · simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      tauto
  have nz (d : ℕ) (hm : d ∈ w) : d ≠ 0 := by
    obtain ⟨t, _, _, hp⟩ := lead d hm
    rintro rfl
    rw [zero_add] at hp
    have h := (Nat.dvd_prime hp).mp (dvd_mul_right 2 5 |>.trans
      (show 10 ∣ 10 * Nat.ofDigits 10 t from dvd_mul_right _ _))
    omega
  intro d hm
  obtain ⟨t, hl', ht, hp⟩ := lead d hm
  have hp' : 0 < Nat.ofDigits 10 t := by
    cases t with
    | nil => simp at hl'
    | cons x xs =>
      have h := nz x (ht _ (by simp))
      rw [Nat.ofDigits_cons]
      omega
  have h := hd d hm
  have h2 : ¬ 2 ∣ d + 10 * Nat.ofDigits 10 t := by
    intro he
    have := (Nat.dvd_prime hp).mp he
    omega
  have h5 : ¬ 5 ∣ d + 10 * Nat.ofDigits 10 t := by
    intro he
    have := (Nat.dvd_prime hp).mp he
    omega
  omega
