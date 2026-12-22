import OMAReductions.R_mo_474015_R1_H2_R1
import Mathlib

private lemma gt_seven_and_cube_floor {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (a : ZMod p) (ha : a ^ 3 = 2) : 7 < p ∧ p + 2 ≤ a.val ^ 3 := by
  have hp_gt7 : 7 < p := by
    by_contra hle
    have hge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · omega
    · omega
    · norm_num at hp
    · omega
    · norm_num at hp
    · revert a ha
      decide
  refine ⟨hp_gt7, ?_⟩
  letI : NeZero p := ⟨by omega⟩
  have hcast : ((a.val ^ 3 : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, ha, Nat.cast_ofNat]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < p)] at hval
  by_contra hlt
  by_cases hlt_p : a.val ^ 3 < p
  · rw [Nat.mod_eq_of_lt hlt_p] at hval
    by_cases ha1 : a.val ≤ 1
    · interval_cases a.val <;> omega
    · have : 2 ^ 3 ≤ a.val ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  · have hcases : a.val ^ 3 = p ∨ a.val ^ 3 = p + 1 := by omega
    rcases hcases with heq | heq
    · rw [heq, Nat.mod_self] at hval
      omega
    · rw [heq, Nat.add_comm p 1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < p)] at hval
      omega

theorem OMA.solution : OMA.R_mo_474015_R1_H2_R1.H1 := by
  rintro ⟨K, hK1, hcore⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  refine ⟨1 / (K : ℝ), div_pos one_pos hKpos, ?_⟩
  intro M
  obtain ⟨x, hxM, hbound⟩ := hcore M
  refine ⟨x, hxM, ?_⟩
  have hsub :
      {p : ℕ | p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
        ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ (1 / (K : ℝ)) * (p : ℝ)} ⊆
      {p : ℕ | 7 < p ∧ p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
        ∃ a : ZMod p, a ^ 3 = 2 ∧ p + 2 ≤ a.val ^ 3 ∧ K * a.val ≤ p} := by
    rintro p ⟨hpx, hp, hp3, a, ha, ha_le⟩
    obtain ⟨hp7, hcube⟩ := gt_seven_and_cube_floor hp hp3 a ha
    have hmul : (K : ℝ) * (a.val : ℝ) ≤ (p : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ha_le hKpos.le
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hKpos), one_mul] at h
    exact ⟨hp7, hpx, hp, hp3, a, ha, hcube, by exact_mod_cast hmul⟩
  have hfin :
      {p : ℕ | 7 < p ∧ p ≤ x ∧ p.Prime ∧ p % 3 = 1 ∧
        ∃ a : ZMod p, a ^ 3 = 2 ∧ p + 2 ≤ a.val ^ 3 ∧ K * a.val ≤ p}.Finite :=
    (Set.finite_Iic x).subset fun _ hp => hp.2.1
  exact (Nat.mul_le_mul_left 13 (Set.ncard_le_ncard hsub hfin)).trans hbound
