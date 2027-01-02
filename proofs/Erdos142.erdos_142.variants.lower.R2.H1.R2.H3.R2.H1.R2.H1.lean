import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2
import Mathlib



theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R2.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨hp.ne'⟩
  have hS : E.image (fun x => x.val + 1) ⊆ Finset.Icc 1 p :=
    Finset.image_subset_iff.2 fun x _ => Finset.mem_Icc.2 ⟨by omega, x.val_lt⟩
  rw [← Finset.card_image_of_injective E (f := fun x : ZMod p => x.val + 1)
    (fun _ _ h => ZMod.val_injective p (Nat.succ.inj h))]
  refine le_csSup ⟨p, ?_⟩ ⟨_, hS, (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.apFree_iff
    (by omega)).2 fun ⟨a, d, hd, m⟩ => ?_, rfl⟩
  · rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  have := Finset.mem_Icc.1 (hS (m 0 (by omega)))
  have := Finset.mem_Icc.1 (hS (m 1 (by omega)))
  refine hE ⟨a - 1, d, ?_, fun i hi => ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by
      have := Nat.le_of_dvd hd h
      omega
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (m i hi)
  replace h := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast [ZMod.natCast_zmod_val] at h
  convert hx using 1
  linear_combination -h
