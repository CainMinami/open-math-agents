import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R3
import Mathlib

/-
Proof of `LanderParkinSelfridge.lander_parkin_selfridge.R3.H1` (Fermat 1640 & Euler 1770
three-term theorem for all exponents divisible by 3 or 4).

If `x 0 ^ k = y 0 ^ k + y 1 ^ k` with positive integers and `3 ∣ k ∨ 4 ∣ k`, raising each
variable to the `k / 3`-th or `k / 4`-th power gives a positive solution to `a^3 + b^3 = c^3`
or `a^4 + b^4 = c^4`, contradicting Mathlib's `fermatLastTheoremThree` (Euler 1770) or
`fermatLastTheoremFour` (Fermat 1640).
-/

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R3.H1 := by
  intro k x y _ hdiv hx hy _ hsum
  have heq : y 0 ^ k + y 1 ^ k = x 0 ^ k := by
    have hL : ∑ i : Fin 1, x i ^ k = x 0 ^ k := by simp
    have hR : ∑ j : Fin 2, y j ^ k = y 0 ^ k + y 1 ^ k := by simp [Fin.sum_univ_two]
    rw [hL, hR] at hsum
    exact hsum.symm
  rcases hdiv with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ha : y 0 ^ t ≠ 0 := (Nat.pow_pos (hy 0)).ne'
    have hb : y 1 ^ t ≠ 0 := (Nat.pow_pos (hy 1)).ne'
    have hc : x 0 ^ t ≠ 0 := (Nat.pow_pos (hx 0)).ne'
    have h3 : (y 0 ^ t) ^ 3 + (y 1 ^ t) ^ 3 = (x 0 ^ t) ^ 3 := by
      simpa only [← pow_mul, mul_comm t 3] using heq
    exact fermatLastTheoremThree (y 0 ^ t) (y 1 ^ t) (x 0 ^ t) ha hb hc h3
  · have ha : y 0 ^ t ≠ 0 := (Nat.pow_pos (hy 0)).ne'
    have hb : y 1 ^ t ≠ 0 := (Nat.pow_pos (hy 1)).ne'
    have hc : x 0 ^ t ≠ 0 := (Nat.pow_pos (hx 0)).ne'
    have h4 : (y 0 ^ t) ^ 4 + (y 1 ^ t) ^ 4 = (x 0 ^ t) ^ 4 := by
      simpa only [← pow_mul, mul_comm t 4] using heq
    exact fermatLastTheoremFour (y 0 ^ t) (y 1 ^ t) (x 0 ^ t) ha hb hc h4
