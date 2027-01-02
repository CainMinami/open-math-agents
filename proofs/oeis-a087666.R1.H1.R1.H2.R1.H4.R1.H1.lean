import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Construct bounded integer carries from the prefix congruences. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro r a b hr h
  let S := fun k : ℕ => ∑ i ∈ range k, 3^i * r i
  have hs (k : ℕ) : S (k+1) = S k + 3^k*r k := sum_range_succ _ _
  have hl (k : ℕ) : S k < 3^k := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [hs, pow_succ]
      have := Nat.mul_le_mul_left (3^k) (show r k ≤ 2 from Nat.le_of_lt_succ (hr k))
      omega
  have hex (k : ℕ) : ∃ c : ℕ, b*S k + 3^k*c = a + 3^k*b := by
    have hu : b*S k ≤ a + 3^k*b := by
      have := Nat.mul_le_mul_right b (hl k).le
      rw [mul_comm b]
      omega
    have hm : b*S k ≡ a + 3^k*b [MOD 3^k] := by
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_left]
      exact h k
    obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hu).mp hm
    exact ⟨c, by omega⟩
  choose c hc using hex
  refine ⟨c,fun i => ?_⟩
  have hp : 0 < (3:ℕ)^i := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    have ha : a ≤ 3^i*a := Nat.le_mul_of_pos_left _ hp
    rw [mul_add]
    have := hc i
    omega
  · have ht := hc (i+1)
    rw [hs, pow_succ] at ht
    apply mul_left_cancel₀ hp.ne'
    nlinarith only [ht, hc i]
