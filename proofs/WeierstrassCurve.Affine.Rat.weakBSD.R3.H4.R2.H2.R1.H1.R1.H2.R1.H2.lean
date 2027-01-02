import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Source: port of the merged proof of WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H2.R1.H2 on main (credit carried over from the previous proof)

open Polynomial

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro F _ _ W
  classical
  have := Fintype.ofFinite F
  let A := Finset.univ.filter fun p : F × F => W.toAffine.Nonsingular p.1 p.2
  have hA : A.card ≤ 2 * Fintype.card F := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => Finset.mem_univ _) 2
      fun x _ => ?_
    have m : (W.toAffine.polynomial.map (evalRingHom x)).Monic := WeierstrassCurve.Affine.monic_polynomial.map _
    refine (Finset.card_le_card_of_injOn Prod.snd
      (t := (W.toAffine.polynomial.map (evalRingHom x)).roots.toFinset) (fun p hp => ?_) fun p hp q hq e => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq ?_))
    · obtain ⟨h, rfl⟩ := Finset.mem_filter.1 hp
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots m.ne_zero, IsRoot, eval_map, eval₂_evalRingHom]
      exact (Finset.mem_filter.1 h).2.1
    · exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) e
    · rw [WeierstrassCurve.Affine.monic_polynomial.natDegree_map, WeierstrassCurve.Affine.natDegree_polynomial]
  have hN : Nat.card W.toAffine.Point = A.card + 1 := by
    rw [Nat.card_congr (show _ ≃ Option _ from WeierstrassCurve.Affine.nonsingularPointEquiv W.toAffine),
      Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have r : (A.card : ℝ) ≤ 2 * Fintype.card F := mod_cast hA
  have := A.card.cast_nonneg (α := ℝ)
  rw [hN, Nat.card_eq_fintype_card, abs_le]
  push_cast
  constructor <;> linarith
