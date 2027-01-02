import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R3_H2_R2
import Mathlib

/-!
# Behrend's lower bound for r_3

Step H1 of reduction R1.H2.R2.H1.R3.H1.R2.H2.R2 of Erdős 142 (reduction by @DPS0340): there is
C > 0 with N exp(-C √(log N)) ≤ r_3(N) for all large N. This is Behrend's theorem (1946), a
known result, not a new one.

Proof. Mathlib's formalization of Behrend's construction (`Behrend.roth_lower_bound`, by
Yaël Dillies and Bhavik Mehta) gives N exp(-4 √(log N)) ≤ rothNumberNat N for every N, where
rothNumberNat N is the largest size of a three-term-progression-free subset of {0, ..., N - 1}.
Shifting such a set by one gives a subset of [1, N] with no progression a, a + d, a + 2d,
d > 0, so rothNumberNat N ≤ r_3(N). Hence C = 4 works for every N.

(The earlier version of this file used lemmas apFree_iff and card_le_r copied from reduction R3 of
Erdős 142, credit @mucoucah; the shorter proof below inlines the same shift argument.)
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H1_R3_H2_R2.H1 := by
  classical
  refine ⟨4, by norm_num, .of_forall fun N => Behrend.roth_lower_bound.trans ?_⟩
  obtain ⟨t, ht, hc, hf⟩ := rothNumberNat_spec N
  rw [← hc, ← Finset.card_image_of_injective t (add_left_injective 1)]
  refine Nat.cast_le.2 (le_csSup ⟨N, ?_⟩ ⟨_, ?_, ?_, rfl⟩)
  · rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    have := Finset.mem_range.1 (ht hx)
    simp
    omega
  · rintro T hT ⟨a, d, hcard, rfl⟩
    rcases d.eq_zero_or_pos with rfl | hd
    · rw [← hcard]
      exact (Set.encard_le_encard (by rintro _ ⟨n, -, rfl⟩; simp)).trans_eq (Set.encard_singleton a)
    · have m (i : ℕ) (hi : i < 3) : ∃ x ∈ t, x + 1 = a + i * d := by
        simpa [mul_comm] using hT ⟨i, by exact_mod_cast hi, rfl⟩
      obtain ⟨x, hx, ex⟩ := m 0 (by norm_num)
      obtain ⟨y, hy, ey⟩ := m 1 (by norm_num)
      obtain ⟨z, hz, ez⟩ := m 2 (by norm_num)
      have := hf hx hy hz (by omega)
      omega
