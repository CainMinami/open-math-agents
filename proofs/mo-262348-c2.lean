import OMAStatements.S_mo_262348_c2
import Mathlib.Init

open OMA.S_mo_262348_c2

private theorem axes (n i j : Nat) (hn : 0 < n) :
    survives n i j ↔ i < n ∧ j < n ∧ (i = 0 ∨ j = 0) := by
  constructor
  · intro h
    have hi : i < n := by
      apply Nat.lt_of_not_ge
      intro bad
      exact h ⟨n, 0, bad, Nat.zero_le _, by omega, by simp⟩
    have hj : j < n := by
      apply Nat.lt_of_not_ge
      intro bad
      exact h ⟨0, n, Nat.zero_le _, bad, by omega, by simp⟩
    refine ⟨hi, hj, ?_⟩
    by_cases e : i = 0
    · exact Or.inl e
    · right
      by_cases f : j = 0
      · exact f
      · exact False.elim (h ⟨1, 1, by omega, by omega, by decide, rfl⟩)
  · rintro ⟨hi, hj, h⟩ ⟨r, s, hr, hs, hp, he⟩
    rw [Nat.mod_eq_of_lt (show r < n by omega),
        Nat.mod_eq_of_lt (show s < n by omega)] at he
    omega

theorem OMA.solution : type_of% @OMA.S_mo_262348_c2.main := by
  intro n k hn hk i j
  rw [axes n i j hn]
  unfold weight
  constructor
  · rintro ⟨⟨hi, hj, hij⟩, he⟩
    rw [Nat.mod_eq_of_lt hi] at he
    by_cases h : j+k < n
    · rw [Nat.mod_eq_of_lt h] at he
      omega
    · rw [Nat.mod_eq_sub_mod (show j+k ≥ n by omega),
          Nat.mod_eq_of_lt (show j+k-n < n by omega)] at he
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨hp, rfl, rfl⟩)
    · exact ⟨by omega, by rw [Nat.zero_add]⟩
    · exact ⟨by omega, by rw [Nat.sub_add_cancel (by omega : k ≤ n), Nat.mod_self, Nat.zero_mod]⟩
