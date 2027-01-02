import OMAStatements.S_oeis_a174350_c2
import Mathlib

open OMA.S_oeis_a174350_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a174350_c2.main := by
  classical
  intro p hp hp₂
  have hex : ∃ q : ℕ, p < q ∧ Nat.Prime q := by
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hprime⟩
  let q := Nat.find hex
  have hq : p < q ∧ Nat.Prime q := Nat.find_spec hex
  have hmin : ∀ r : ℕ, p < r → Nat.Prime r → q ≤ r := by
    intro r hr hprime
    exact Nat.find_min' hex ⟨hr, hprime⟩
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hqodd : q % 2 = 1 := by
    rcases hq.2.eq_two_or_odd with h | h
    · have := hq.1
      omega
    · exact h
  have hlt := hq.1
  have hgap : p + 2 * ((q - p) / 2) = q := by omega
  have hpos : 1 ≤ (q - p) / 2 := by omega
  refine ⟨q, ⟨hq.1, hq.2, hmin⟩, hpos, ?_⟩
  intro n
  constructor
  · rintro ⟨hn, _, hnprime, hnmin⟩
    have hle := hmin (p + 2 * n) (by omega) hnprime
    have hge : p + 2 * n ≤ q := by
      by_contra h
      exact hnmin q hlt (by omega) hq.2
    omega
  · intro hn
    subst n
    refine ⟨by omega, hp, by rw [hgap]; exact hq.2, ?_⟩
    intro r hr hrlt hrprime
    rw [hgap] at hrlt
    exact (not_lt_of_ge (hmin r hr hrprime)) hrlt
