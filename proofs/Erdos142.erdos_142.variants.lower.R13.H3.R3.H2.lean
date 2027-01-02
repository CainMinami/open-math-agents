import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R13.H3.R3.H2 | PR 77480 | by LB3 (claude-code, claude-opus-5-5)

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3.H2 := by
  intro N hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  refine ⟨p, hp, by omega, by omega, fun S hS =>
    ⟨S.image Nat.cast, card_image_of_injOn fun u hu v hv h => ?_, ?_⟩⟩
  · have := mem_Icc.1 (hS hu)
    have := mem_Icc.1 (hS hv)
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h) (by omega) (by omega)
  rintro k hk ⟨a, d, hd, hm⟩
  simp only [mem_image] at hm
  choose! x hx hxa using hm
  have bd i (hi : i < k) := mem_Icc.1 (hS (hx i hi))
  have lin : ∀ i < k, (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
    intro i hi
    induction i with
    | zero => simp
    | succ n ih =>
      have := bd n (by omega)
      have := bd (n+1) hi
      have := bd 0 (by omega)
      have := bd 1 (by omega)
      have := Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) (x := (x (n+1) : ℤ) - x n - ((x 1 : ℤ) - x 0))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
          push_cast
          rw [hxa _ hi, hxa n (by omega), hxa 1 (by omega), hxa 0 (by omega)]
          simp
          ring)) (abs_lt.2 ⟨by omega, by omega⟩)
      have := ih (by omega)
      push_cast
      linarith
  have ne : x 1 ≠ x 0 := by
    intro h
    have e := hxa 1 (by omega)
    rw [h, hxa 0 (by omega)] at e
    exact hd (by simpa [eq_comm] using e)
  rcases ne.lt_or_gt with h | h
  · refine ⟨x (k-1), x 0 - x 1, by omega, fun i hi => ?_⟩
    have e : x (k-1) + i * (x 0 - x 1) = x (k-1-i) := by
      zify [h.le]
      rw [lin (k-1) (by omega), lin (k-1-i) (by omega), Nat.cast_sub (by omega : i ≤ k-1)]
      ring
    exact e ▸ hx _ (by omega)
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    have e : x 0 + i * (x 1 - x 0) = x i := by
      zify [h.le]
      exact (lin i hi).symm
    exact e ▸ hx i hi
