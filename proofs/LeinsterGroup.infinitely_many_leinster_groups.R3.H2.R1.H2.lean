import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1
import Mathlib

-- Step LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R1.H2: hypothesis H2 of reduction LeinsterGroup.infinitely_many_leinster_groups.R3.H2.R1
-- Credit: @chelindos-eng

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R3_H2_R1.H2 := by
  intro m _ d hd
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.1 hd
  have hx : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd ((m/d : ℕ) : ZMod m))) = d := by
    rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ hm,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdm), Nat.div_div_self hdm hm]
  have key (K : Subgroup (Multiplicative (ZMod m))) (hK : Nat.card K = d) :
      (K : Set (Multiplicative (ZMod m))) = {y | y ^ d = 1} := by
    refine Set.eq_of_subset_of_ncard_le (fun y hy => ?_) ?_ (Set.toFinite _)
    · simpa [hK] using congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, hy⟩ : K)))
    · rw [← Nat.card_coe_set_eq (K : Set (Multiplicative (ZMod m)))]
      change _ ≤ Nat.card K
      rw [hK, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      exact IsCyclic.card_pow_eq_one_le (Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm))
  exact ⟨⟨_, inferInstance⟩, hx, fun H h => Subtype.ext (SetLike.coe_injective ((key _ h).trans (key _ hx).symm))⟩
