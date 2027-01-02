import OMAStatements.S_oeis_a360425_c2
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

open OMA.S_oeis_a360425_c2

private theorem sum_double (m t : Nat) (hm : 0 < m) :
    2 * sumGcd m t + t ≤ sumGcd (2*m) (2*t) := by
  induction t with
  | zero => simp [sumGcd]
  | succ t ih =>
    have hi : 2 * (t+1) = (2*t+1)+1 := by omega
    simp only [hi, sumGcd]
    have he : Nat.gcd ((2*t+1)+1) (2*m) = 2 * Nat.gcd (t+1) m := by
      rw [← hi, Nat.gcd_mul_left]
    have ho : 0 < Nat.gcd (2*t+1) (2*m) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a360425_c2.main := by
  change (∀ m, 2 * pillai m + m ≤ pillai (2*m)) ∧ record 1 ∧ _
  have hd (m : Nat) : 2 * pillai m + m ≤ pillai (2*m) := by
    cases m with
    | zero => decide
    | succ m => exact sum_double (m+1) (m+1) (by omega)
  refine ⟨hd, ⟨by omega, ?_⟩, ?_⟩
  · intro i hi hlt
    omega
  · intro m hm
    classical
    have hex : ∃ n, m < n ∧ pillai m < pillai n := by
      refine ⟨2*m, ?_, ?_⟩
      · have := hm.1
        omega
      · have := hm.1
        have := hd m
        omega
    have hs := Nat.find_spec hex
    refine ⟨Nat.find hex, ⟨by omega, ?_⟩, hs.1, ?_, ?_⟩
    · intro i hi hin
      rcases lt_trichotomy i m with h | h | h
      · exact (hm.2 i hi h).trans hs.2
      · simpa [h] using hs.2
      · have hle : pillai i ≤ pillai m := by
          by_contra hn
          exact (Nat.not_le_of_lt hin) (Nat.find_min' hex ⟨h, Nat.lt_of_not_ge hn⟩)
        exact hle.trans_lt hs.2
    · apply Nat.find_min' hex
      have := hm.1
      have := hd m
      exact ⟨by omega, by omega⟩
    · intro i hmi hin hir
      exact (Nat.not_le_of_lt hin) (Nat.find_min' hex ⟨hmi, hir.2 m hm.1 hmi⟩)
