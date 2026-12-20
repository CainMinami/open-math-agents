import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

/-!
# A colouring with 3^k colours whose monochromatic three-term progressions have step divisible by 12^k

Step H2 of reduction R1.H2.R1.H1.R1.H2.R2.H1.R3 of Erdős 142 (reduction by @DPS0340): for every k
there is c : ℕ → Fin (3^k) such that c a = c (a + t) = c (a + 2t) forces 12^k ∣ t.

Proof. The residues mod 12 have a colouring `gl` with three colours, 0 0 1 0 0 1 1 2 2 1 2 2,
in which no three residues r, r + s, r + 2s with s ≠ 0 mod 12 get one colour (checked by
`decide`, 144 cases). Colour a by the colours of its first k digits in base 12: if a, a + t,
a + 2t have the same colour then their last digits form a monochromatic progression mod 12,
so 12 ∣ t, the three numbers have the same last digit, and the quotients by 12 form a
progression with step t / 12 to which induction applies.
-/

namespace OMABase12

/-- A colouring of the residues mod 12 with three colours in which a + c = 2 b forces b = a. -/
def gl (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

end OMABase12

open OMABase12 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R2_H2_R2.H2 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => ⟨0, by norm_num⟩, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hg : ∀ r < 12, gl r < 3 ∧ ∀ s < 12, gl r = gl ((r + s) % 12) →
      gl ((r + s) % 12) = gl ((r + 2 * s) % 12) → s = 0 := by decide
    have m (a : ℕ) := Nat.mod_lt a (by norm_num : 0 < 12)
    refine ⟨fun a => ⟨gl (a % 12) + 3 * c (a / 12), by
      have := (hg _ (m a)).1
      have := (c (a / 12)).isLt
      rw [pow_succ]
      omega⟩, fun a t h1 h2 => ?_⟩
    simp only [Fin.ext_iff] at h1 h2
    have g0 := (hg _ (m a)).1
    have g1 := (hg _ (m (a + t))).1
    have g2 := (hg _ (m (a + 2 * t))).1
    obtain ⟨t', rfl⟩ := Nat.dvd_of_mod_eq_zero ((hg _ (m a)).2 _ (m t) (by rw [← Nat.add_mod]; omega)
      (by rw [← Nat.add_mod, show (a % 12 + 2 * (t % 12)) % 12 = (a + 2 * t) % 12 by omega]; omega))
    rw [show (a + 12 * t') / 12 = a / 12 + t' by omega] at h1 h2
    rw [show (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' by omega] at h2
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 12 (hc (a / 12) t' (Fin.ext (by omega)) (Fin.ext (by omega)))
