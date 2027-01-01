import OMAStatements.S_mo_377323_c2
import Mathlib

namespace Mo377323c2
open OMA.S_mo_377323_c2

lemma formula (g r : ℕ) :
    genericClifford g r = (g : ℤ) - r - ((g / (r + 1) : ℕ) : ℤ) := by
  have hq : g / (r + 1) ≤ g := Nat.div_le_self _ _
  have h1 : g / (r + 1) * (r + 1) ≤ g := Nat.div_mul_le_self _ _
  have h2 : g < (g / (r + 1) + 1) * (r + 1) := by
    have := Nat.lt_div_mul_add (a := g) (b := r + 1) (Nat.succ_pos r)
    nlinarith
  have key : sInf {d : ℕ | 0 ≤ rho g r d} = g + r - g / (r + 1) := by
    apply le_antisymm
    · apply Nat.sInf_le
      simp only [Set.mem_ofPred_eq, rho]
      rw [Nat.cast_sub (by omega)]
      zify at h1
      push_cast at h1 ⊢
      nlinarith
    · apply le_csInf
      · refine ⟨g + r, ?_⟩
        simp only [Set.mem_ofPred_eq, rho]
        push_cast
        ring_nf
        positivity
      · intro d hd
        simp only [Set.mem_ofPred_eq, rho] at hd
        by_contra hlt
        push Not at hlt
        have h3 : g / (r + 1) + 1 + d ≤ g + r := by omega
        zify at h2 h3
        push_cast at *
        nlinarith
  unfold genericClifford
  rw [key, Nat.cast_sub (by omega)]
  push_cast
  ring

lemma defect (g r : ℕ) (hr : 1 ≤ r) :
    2 * (g / (r + 1)) ≤ g / (r - 1 + 1) + g / (r + 1 + 1) + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_contra hlt
  push Not at hlt
  have h1 : g / (s + 1 + 1) * (s + 1 + 1) ≤ g := Nat.div_mul_le_self _ _
  have h2 := Nat.lt_div_mul_add (a := g) (b := s + 1) (Nat.succ_pos _)
  have h3 := Nat.lt_div_mul_add (a := g) (b := s + 1 + 1 + 1) (Nat.succ_pos _)
  generalize g / (s + 1 + 1) = a at *
  generalize g / (s + 1) = x at *
  generalize g / (s + 1 + 1 + 1) = y at *
  have e : x + y + 2 ≤ 2 * a := by omega
  have h2' : g < (x + 1) * (s + 1) := by linarith
  have h3' : g < (y + 1) * (s + 3) := by linarith
  have k1 : g * (s + 3) ≤ (x + 1) * (s + 1) * (s + 3) := Nat.mul_le_mul_right _ h2'.le
  have k2 : g * (s + 1) < (y + 1) * (s + 3) * (s + 1) := Nat.mul_lt_mul_of_pos_right h3' (by omega)
  have k3 : (x + y + 2) * ((s + 1) * (s + 3)) ≤ 2 * a * ((s + 1) * (s + 3)) :=
    Nat.mul_le_mul_right _ e
  have k4 : a * (s + 2) * (2 * (s + 2)) ≤ g * (2 * (s + 2)) := Nat.mul_le_mul_right _ h1
  nlinarith

end Mo377323c2

open Mo377323c2 in
theorem OMA.solution : type_of% @OMA.S_mo_377323_c2.main := by
  refine ⟨formula, ?_, ?_⟩
  · intro g
    simp only [formula]
    constructor
    · intro h
      by_contra hg
      push Not at hg
      obtain ⟨hg7, hg9⟩ := hg
      have h2 := h (g / 2 - 1) (by omega) (by omega)
      have e1 : g / (g / 2 - 1 - 1 + 1) = 2 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have e2 : g / (g / 2 - 1 + 1) = 2 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have e3 : g / (g / 2 - 1 + 1 + 1) = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [e1, e2, e3] at h2
      push_cast [Nat.cast_sub (show 1 ≤ g / 2 - 1 by omega)] at h2
      omega
    · rintro hg r h1 h2
      have hg' : g ≤ 9 := by omega
      have hr' : r ≤ 7 := by omega
      interval_cases r <;> interval_cases g <;> omega
  · intro g r hr
    simp only [formula]
    have := defect g r hr
    have e : ((r - 1 : ℕ) : ℤ) = r - 1 := by omega
    have e' : ((r + 1 : ℕ) : ℤ) = r + 1 := by omega
    rw [e, e']
    generalize g / (r + 1) = a at *
    generalize g / (r - 1 + 1) = b at *
    generalize g / (r + 1 + 1) = c at *
    omega
