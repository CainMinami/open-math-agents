import OMAStatements.S_oeis_a386314_c2
import Mathlib

/-!
Choose a first exponent by residues modulo nine. Increasing it by six
preserves both conditions on the preimage and strictly increases it.
-/

open OMA.S_oeis_a386314_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386314_c2.main := by
  intro t ht
  constructor
  · intro h
    have start : ∃ p, pre p t := by
      have aux (e : ℕ) (he : 0 < e) (hr : 2^e*t % 9 = 4) (hv : 2^e*t % 2 = 0) :
          ∃ p, pre p t := by
        exact ⟨(2^e*t - 1) / 3, ⟨by omega, by omega⟩, e, he, by omega⟩
      by_cases h1 : t % 9 = 2
      · apply aux 1 (by decide) <;> norm_num
        omega
      by_cases h2 : t % 9 = 1
      · apply aux 2 (by decide) <;> norm_num <;> omega
      by_cases h3 : t % 9 = 5
      · apply aux 3 (by decide) <;> norm_num <;> omega
      by_cases h4 : t % 9 = 7
      · apply aux 4 (by decide) <;> norm_num <;> omega
      by_cases h5 : t % 9 = 8
      · apply aux 5 (by decide) <;> norm_num <;> omega
      have h6 : t % 9 = 4 := by
        have hmod : t % 9 % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
        have hlt : t % 9 < 9 := Nat.mod_lt _ (by decide)
        generalize t % 9 = r at hmod hlt h1 h2 h3 h4 h5 ⊢
        omega
      apply aux 6 (by decide)
      · rw [Nat.mul_mod, h6]
        decide
      · norm_num
        omega
    intro n
    induction n with
    | zero =>
      obtain ⟨p, hp⟩ := start
      have ho := hp.1.1
      exact ⟨p, by omega, hp⟩
    | succ n ih =>
      obtain ⟨p, hn, ⟨ho, hc⟩, e, he, hp⟩ := ih
      refine ⟨64*p + 21, by omega, ⟨by omega, by omega⟩, e + 6, by omega, ?_⟩
      rw [pow_add, mul_right_comm (2^e), ← hp]
      ring
  · intro h
    obtain ⟨p, _, _, e, _, hp⟩ := h 0
    intro hz
    have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hz) (2^e)
    rw [← hp] at hd
    omega
