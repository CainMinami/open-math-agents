import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R3
import Mathlib

-- Credit: reduction by @DPS0340
-- Credit: @mucoucah, lemmas of reduction R3 of Erdős 142


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R3.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨hp.ne'⟩
  have hS : E.image (fun x => x.val + 1) ⊆ Finset.Icc 1 p :=
    Finset.image_subset_iff.2 fun x _ => Finset.mem_Icc.2 ⟨by omega, x.val_lt⟩
  rw [← Finset.card_image_of_injective E (f := fun x : ZMod p => x.val + 1)
    (fun _ _ h => ZMod.val_injective p (Nat.succ.inj h))]
  refine le_csSup ⟨p, ?_⟩ ⟨_, hS, fun t ht ⟨a, d, hc, e⟩ => ?_, rfl⟩
  · rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  have m : ∀ i < k, a + i * d ∈ E.image (fun x => x.val + 1) :=
    fun i hi => ht (e ▸ ⟨i, mod_cast hi, by simp⟩)
  have := Finset.mem_Icc.1 (hS (m 0 (by omega)))
  have := Finset.mem_Icc.1 (hS (m 1 (by omega)))
  have hd : d ≠ 0 := by
    rintro rfl
    have : t ⊆ {a} := by
      rw [e]
      rintro _ ⟨i, -, rfl⟩
      simp
    obtain rfl | rfl := Set.subset_singleton_iff_eq.1 this <;> simp at hc <;> norm_cast at hc <;> omega
  refine (hE ⟨a - 1, d, ?_, fun i hi => ?_⟩).elim
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h
      omega
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (m i hi)
  replace h := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast [ZMod.natCast_zmod_val] at h
  convert hx using 1
  linear_combination -h
